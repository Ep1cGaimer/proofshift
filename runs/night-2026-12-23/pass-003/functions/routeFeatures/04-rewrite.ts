export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const result: LineFeature[] = [];
  const length = routes.length;

  for (let i = 0; i < length; i++) {
    if (!(i in routes)) continue;

    const route = routes[i];
    const width = route.id === selectedId ? 7 : 4;
    const segments: RoadQualitySegment[] = route.quality_segments.length
      ? route.quality_segments
      : [{
          encoded_polyline: route.encoded_polyline,
          road_quality: null,
          observation_count: 0,
          confidence: 0,
          status: "unknown",
        }];
    const count = segments.length;

    for (let j = 0; j < count; j++) {
      if (j in segments) {
        result.push(feature(segments[j], route.id, width));
      }
    }
  }

  return result;
}
