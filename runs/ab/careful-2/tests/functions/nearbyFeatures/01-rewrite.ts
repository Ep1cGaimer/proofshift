export function nearbyFeatures(nearbySegments: RoadQualitySegment[]): LineFeature[] {
  const count = nearbySegments.length;
  const features: LineFeature[] = [];
  for (let i = 0; i < count; i++) {
    const segment = nearbySegments[i];
    const color = qualityColor(segment.road_quality);
    // decode returns fresh [lat, lng] pairs, so they can be swapped in place.
    const coordinates = polyline.decode(segment.encoded_polyline) as Position[];
    for (let j = 0; j < coordinates.length; j++) {
      const pair = coordinates[j];
      const lat = pair[0];
      pair[0] = pair[1];
      pair[1] = lat;
    }
    features.push({
      type: "Feature",
      properties: { color, routeId: undefined, width: undefined },
      geometry: { type: "LineString", coordinates },
    });
  }
  return features;
}
