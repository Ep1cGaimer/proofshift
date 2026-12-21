function decodeLngLat(text: string): Position[] {
  const coordinates: Position[] = [];
  const length = text.length;
  let index = 0;
  let lat = 0;
  let lng = 0;
  while (index < length) {
    let byte = 0;
    let shift = 1;
    let result = 0;
    do {
      byte = text.charCodeAt(index++) - 63;
      result += (byte & 0x1f) * shift;
      shift *= 32;
    } while (byte >= 0x20);
    if (result < 0x40000000) lat += result & 1 ? ~(result >> 1) : result >> 1;
    else lat += result & 1 ? (-result - 1) / 2 : result / 2;
    shift = 1;
    result = 0;
    do {
      byte = text.charCodeAt(index++) - 63;
      result += (byte & 0x1f) * shift;
      shift *= 32;
    } while (byte >= 0x20);
    if (result < 0x40000000) lng += result & 1 ? ~(result >> 1) : result >> 1;
    else lng += result & 1 ? (-result - 1) / 2 : result / 2;
    coordinates.push([lng / 100000, lat / 100000]);
  }
  return coordinates;
}

function fastFeature(segment: RoadQualitySegment, routeId?: string, width?: number): LineFeature {
  return {
    type: "Feature",
    properties: { color: qualityColor(segment.road_quality), routeId, width },
    geometry: { type: "LineString", coordinates: decodeLngLat(segment.encoded_polyline) },
  };
}

export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  const features: LineFeature[] = [];
  for (const route of routes) {
    const width = route.id === selectedId ? 7 : 4;
    const segments: RoadQualitySegment[] = route.quality_segments.length
      ? route.quality_segments
      : [{ encoded_polyline: route.encoded_polyline, road_quality: null, observation_count: 0, confidence: 0, status: "unknown" }];
    for (const segment of segments) features.push(fastFeature(segment, route.id, width));
  }
  return features;
}
