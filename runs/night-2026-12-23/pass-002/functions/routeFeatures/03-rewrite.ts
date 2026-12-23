export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const result: LineFeature[] = [];

  for (let i = 0; i < routes.length; i++) {
    if (!(i in routes)) continue;

    const route = routes[i];
    const width = route.id === selectedId ? 7 : 4;
    const segments = route.quality_segments.length ? route.quality_segments : undefined;

    if (segments) {
      for (let j = 0; j < segments.length; j++) {
        if (!(j in segments)) continue;
        result.push(feature(segments[j], route.id, width));
      }
    } else {
      result.push(feature({
        encoded_polyline: route.encoded_polyline,
        road_quality: null,
        observation_count: 0,
        confidence: 0,
        status: "unknown",
      }, route.id, width));
    }
  }

  return result;
}
