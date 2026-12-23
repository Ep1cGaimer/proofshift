export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const result: LineFeature[] = [];

  for (let i = 0, n = routes.length; i < n; i++) {
    if (!(i in routes)) continue;

    const route = routes[i];
    const active = route.id === selectedId;
    const segments = route.quality_segments.length ? route.quality_segments : undefined;

    if (segments === undefined) {
      const segment: RoadQualitySegment = {
        encoded_polyline: route.encoded_polyline,
        road_quality: null,
        observation_count: 0,
        confidence: 0,
        status: "unknown",
      };
      result.push(feature(segment, route.id, active ? 7 : 4));
    } else {
      for (let j = 0, m = segments.length; j < m; j++) {
        if (j in segments) {
          result.push(feature(segments[j], route.id, active ? 7 : 4));
        }
      }
    }
  }

  return result;
}
