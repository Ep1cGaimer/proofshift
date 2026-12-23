export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const result: LineFeature[] = [];

  for (let i = 0, length = routes.length; i < length; i++) {
    if (!(i in routes)) continue;

    const route = routes[i];
    const width = route.id === selectedId ? 7 : 4;

    if (route.quality_segments.length) {
      const segments = route.quality_segments;
      for (let j = 0, count = segments.length; j < count; j++) {
        if (j in segments) {
          result.push(feature(segments[j], route.id, width));
        }
      }
    } else {
      const segment: RoadQualitySegment = {
        encoded_polyline: route.encoded_polyline,
        road_quality: null,
        observation_count: 0,
        confidence: 0,
        status: "unknown",
      };
      result.push(feature(segment, route.id, width));
    }
  }

  return result;
}
