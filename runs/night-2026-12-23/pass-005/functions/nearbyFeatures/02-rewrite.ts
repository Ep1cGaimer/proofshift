export function nearbyFeatures(nearbySegments: RoadQualitySegment[]): LineFeature[] {
  return nearbySegments.map((segment) => {
    const properties = {
      color: qualityColor(segment.road_quality),
      routeId: undefined,
      width: undefined,
    };
    const coordinates = polyline.decode(segment.encoded_polyline);

    for (let i = 0; i < coordinates.length; i++) {
      const point = coordinates[i];
      const lat = point[0];
      point[0] = point[1];
      point[1] = lat;
    }

    return {
      type: "Feature",
      properties,
      geometry: {
        type: "LineString",
        coordinates: coordinates as Position[],
      },
    };
  });
}
