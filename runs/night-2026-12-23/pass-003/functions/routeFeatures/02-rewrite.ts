export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const result: LineFeature[] = [];

  for (let i = 0, length = routes.length; i < length; i++) {
    if (!(i in routes)) continue;

    const route = routes[i];
    const active = route.id === selectedId;
    const segments: RoadQualitySegment[] = route.quality_segments.length
      ? route.quality_segments
      : [{ encoded_polyline: route.encoded_polyline, road_quality: null, observation_count: 0, confidence: 0, status: "unknown" }];

    for (let j = 0, count = segments.length; j < count; j++) {
      if (j in segments) {
        result.push(feature(segments[j], route.id, active ? 7 : 4));
      }
    }
  }

  return result;
}
