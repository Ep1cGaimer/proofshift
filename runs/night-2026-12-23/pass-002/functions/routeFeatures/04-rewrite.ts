export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const result: LineFeature[] = [];

  routes.forEach((route) => {
    const width = route.id === selectedId ? 7 : 4;
    const segments = route.quality_segments.length ? route.quality_segments : undefined;

    if (segments) {
      segments.forEach((segment) => {
        result.push(feature(segment, route.id, width));
      });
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
  });

  return result;
}
