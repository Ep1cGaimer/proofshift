function routeLineFeature(
  segment: RoadQualitySegment,
  routeId: string,
  width: number,
): LineFeature {
  const color = qualityColor(segment.road_quality);
  const coordinates = polyline.decode(segment.encoded_polyline);

  for (let i = 0; i < coordinates.length; i++) {
    const point = coordinates[i];
    const lat = point[0];
    point[0] = point[1];
    point[1] = lat;
  }

  return {
    type: "Feature",
    properties: { color, routeId, width },
    geometry: { type: "LineString", coordinates },
  };
}

export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  return routes.flatMap((route) => {
    const active = route.id === selectedId;
    const segments: RoadQualitySegment[] = route.quality_segments.length
      ? route.quality_segments
      : [{ encoded_polyline: route.encoded_polyline, road_quality: null, observation_count: 0, confidence: 0, status: "unknown" }];
    return segments.map((segment) => routeLineFeature(segment, route.id, active ? 7 : 4));
  });
}
