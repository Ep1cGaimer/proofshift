export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const result: LineFeature[] = [];
  const routeCount = routes.length;

  for (let i = 0; i < routeCount; i++) {
    if (!(i in routes)) continue;

    const route = routes[i];
    const active = route.id === selectedId;
    const segments: RoadQualitySegment[] = route.quality_segments.length
      ? route.quality_segments
      : [{ encoded_polyline: route.encoded_polyline, road_quality: null, observation_count: 0, confidence: 0, status: "unknown" }];
    const width = active ? 7 : 4;
    const segmentCount = segments.length;

    for (let j = 0; j < segmentCount; j++) {
      if (j in segments) {
        result.push(feature(segments[j], route.id, width));
      }
    }
  }

  return result;
}
