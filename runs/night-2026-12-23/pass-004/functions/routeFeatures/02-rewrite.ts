export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  return routes.flatMap((route) => {
    const active = route.id === selectedId;
    const segments: RoadQualitySegment[] = route.quality_segments.length
      ? route.quality_segments
      : [{ encoded_polyline: route.encoded_polyline, road_quality: null, observation_count: 0, confidence: 0, status: "unknown" }];
    return segments.map((segment) => routeLineFeature(segment, route.id, active ? 7 : 4));
  });
}

function routeLineFeature(segment: RoadQualitySegment, routeId?: string, width?: number): LineFeature {
  return {
    type: "Feature",
    properties: { color: qualityColor(segment.road_quality), routeId, width },
    geometry: {
      type: "LineString",
      coordinates: routeCoordinates(segment.encoded_polyline),
    },
  };
}

function routeCoordinates(encoded: string): Position[] {
  const coordinates = polyline.decode(encoded);
  for (let i = 0; i < coordinates.length; i++) {
    const point = coordinates[i];
    const latitude = point[0];
    point[0] = point[1];
    point[1] = latitude;
  }
  return coordinates as Position[];
}
