export function nearbyFeatures(nearbySegments: RoadQualitySegment[]): LineFeature[] {
  return nearbySegments.map((segment) => {
    const coordinates: Position[] = [];
    for (const point of polyline.decode(segment.encoded_polyline)) coordinates.push([point[1], point[0]]);
    return {
      type: "Feature",
      properties: { color: qualityColor(segment.road_quality), routeId: undefined, width: undefined },
      geometry: { type: "LineString", coordinates },
    };
  });
}
