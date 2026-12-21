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

export function nearbyFeatures(nearbySegments: RoadQualitySegment[]): LineFeature[] {
  return nearbySegments.map((segment) => fastFeature(segment));
}
