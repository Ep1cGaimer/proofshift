export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  return routes.flatMap((route) => {
    const active = route.id === selectedId;
    const segments: RoadQualitySegment[] = route.quality_segments.length
      ? route.quality_segments
      : [{ encoded_polyline: route.encoded_polyline, road_quality: null, observation_count: 0, confidence: 0, status: "unknown" }];

    return segments.map((segment) => {
      const routeId = route.id;
      const width = active ? 7 : 4;
      const color = qualityColor(segment.road_quality);
      const coordinates = polyline.decode(segment.encoded_polyline) as Position[];

      for (let i = 0; i < coordinates.length; i++) {
        const point = coordinates[i];
        const latitude = point[0];
        point[0] = point[1];
        point[1] = latitude;
      }

      return {
        type: "Feature",
        properties: { color, routeId, width },
        geometry: { type: "LineString", coordinates },
      };
    });
  });
}
