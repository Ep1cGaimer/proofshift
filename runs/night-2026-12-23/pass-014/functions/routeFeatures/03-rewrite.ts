export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  return routes.flatMap((route) => {
    const active = route.id === selectedId;

    if (route.quality_segments.length) {
      const width = active ? 7 : 4;
      return route.quality_segments.map((segment) => feature(segment, route.id, width));
    }

    const segment: RoadQualitySegment = {
      encoded_polyline: route.encoded_polyline,
      road_quality: null,
      observation_count: 0,
      confidence: 0,
      status: "unknown",
    };
    return feature(segment, route.id, active ? 7 : 4);
  });
}
