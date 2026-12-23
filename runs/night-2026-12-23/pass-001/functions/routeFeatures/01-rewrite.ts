export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  return routes.flatMap((route) => {
    const active = route.id === selectedId;
    if (route.quality_segments.length) {
      return route.quality_segments.map((segment) =>
        feature(segment, route.id, active ? 7 : 4)
      );
    }
    return [
      feature(
        {
          encoded_polyline: route.encoded_polyline,
          road_quality: null,
          observation_count: 0,
          confidence: 0,
          status: "unknown",
        },
        route.id,
        active ? 7 : 4
      ),
    ];
  });
}
