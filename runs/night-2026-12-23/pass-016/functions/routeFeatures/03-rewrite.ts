export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const routeCount = routes.length;

  if (routeCount === 1 && 0 in routes) {
    const route = routes[0];
    const active = route.id === selectedId;
    const segments: RoadQualitySegment[] = route.quality_segments.length
      ? route.quality_segments
      : [{ encoded_polyline: route.encoded_polyline, road_quality: null, observation_count: 0, confidence: 0, status: "unknown" }];

    return segments.map((segment) => feature(segment, route.id, active ? 7 : 4));
  }

  const result: LineFeature[] = [];

  for (let i = 0; i < routeCount; i++) {
    if (!(i in routes)) continue;

    const route = routes[i];
    const active = route.id === selectedId;
    const segments: RoadQualitySegment[] = route.quality_segments.length
      ? route.quality_segments
      : [{ encoded_polyline: route.encoded_polyline, road_quality: null, observation_count: 0, confidence: 0, status: "unknown" }];
    const segmentCount = segments.length;

    for (let j = 0; j < segmentCount; j++) {
      if (j in segments) {
        result.push(feature(segments[j], route.id, active ? 7 : 4));
      }
    }
  }

  return result;
}
