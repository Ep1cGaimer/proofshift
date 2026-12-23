export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const result: LineFeature[] = [];
  const routeCount = routes.length;

  for (let i = 0; i < routeCount; i++) {
    if (!(i in routes)) continue;

    const route = routes[i];
    const active = route.id === selectedId;

    if (route.quality_segments.length) {
      const segments = route.quality_segments;
      const segmentCount = segments.length;

      for (let j = 0; j < segmentCount; j++) {
        if (!(j in segments)) continue;
        result[result.length] = feature(segments[j], route.id, active ? 7 : 4);
      }
    } else {
      const segment: RoadQualitySegment = {
        encoded_polyline: route.encoded_polyline,
        road_quality: null,
        observation_count: 0,
        confidence: 0,
        status: "unknown",
      };
      result[result.length] = feature(segment, route.id, active ? 7 : 4);
    }
  }

  return result;
}
