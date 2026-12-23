export function nearbyFeatures(nearbySegments: RoadQualitySegment[]): LineFeature[] {
  return nearbySegments.map((segment) => {
    const color = qualityColor(segment.road_quality);
    const coordinates = polyline.decode(segment.encoded_polyline) as Position[];

    for (let i = 0; i < coordinates.length; i++) {
      const point = coordinates[i];
      const lat = point[0];
      point[0] = point[1];
      point[1] = lat;
    }

    return {
      type: "Feature",
      properties: { color, routeId: undefined, width: undefined },
      geometry: { type: "LineString", coordinates },
    };
  });
}
