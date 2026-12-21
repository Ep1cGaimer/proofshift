function lineFeature(encoded: string, quality: number | null, routeId: string, width: number): LineFeature {
  const color = qualityColor(quality);
  // decode returns fresh [lat, lng] pairs, so they can be swapped in place.
  const coordinates = polyline.decode(encoded) as Position[];
  for (let j = 0; j < coordinates.length; j++) {
    const pair = coordinates[j];
    const lat = pair[0];
    pair[0] = pair[1];
    pair[1] = lat;
  }
  return {
    type: "Feature",
    properties: { color, routeId, width },
    geometry: { type: "LineString", coordinates },
  };
}

export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const features: LineFeature[] = [];
  for (let i = 0; i < routes.length; i++) {
    const route = routes[i];
    const routeId = route.id;
    const width = routeId === selectedId ? 7 : 4;
    const segments = route.quality_segments;
    if (segments.length) {
      for (let k = 0; k < segments.length; k++) {
        const segment = segments[k];
        features.push(lineFeature(segment.encoded_polyline, segment.road_quality, routeId, width));
      }
    } else {
      features.push(lineFeature(route.encoded_polyline, null, routeId, width));
    }
  }
  return features;
}
