function lineFeature(encoded: string, quality: number | null, routeId: string, width: number): LineFeature {
  return {
    type: "Feature",
    properties: { color: qualityColor(quality), routeId, width },
    geometry: {
      type: "LineString",
      coordinates: polyline.decode(encoded).map((point) => [point[1], point[0]]),
    },
  };
}

export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const features: LineFeature[] = [];
  for (const route of routes) {
    const width = route.id === selectedId ? 7 : 4;
    if (route.quality_segments.length) {
      for (const segment of route.quality_segments) {
        features.push(lineFeature(segment.encoded_polyline, segment.road_quality, route.id, width));
      }
    } else {
      features.push(lineFeature(route.encoded_polyline, null, route.id, width));
    }
  }
  return features;
}
