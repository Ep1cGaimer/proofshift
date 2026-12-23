export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const result: LineFeature[] = [];
  const routeCount = routes.length;
  let count = 0;

  for (let i = 0; i < routeCount; i++) {
    if (!(i in routes)) continue;

    const route = routes[i];
    const width = route.id === selectedId ? 7 : 4;

    if (route.quality_segments.length) {
      const segments = route.quality_segments;
      const segmentCount = segments.length;

      for (let j = 0; j < segmentCount; j++) {
        if (!(j in segments)) continue;
        result[count++] = feature(segments[j], route.id, width);
      }
    } else {
      const segment: RoadQualitySegment = {
        encoded_polyline: route.encoded_polyline,
        road_quality: null,
        observation_count: 0,
        confidence: 0,
        status: "unknown",
      };
      result[count++] = feature(segment, route.id, width);
    }
  }

  return result;
}
