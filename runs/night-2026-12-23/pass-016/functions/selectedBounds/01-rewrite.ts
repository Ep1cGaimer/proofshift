export function selectedBounds(encoded: string): Bounds {
  const points = polyline.decode(encoded);
  const lngs = points as unknown as number[];
  let minLat = Infinity;
  let maxLat = -Infinity;

  for (let i = 0; i < points.length; i++) {
    const point = points[i];
    const lng = point[1];
    const lat = point[0];
    minLat = Math.min(minLat, lat);
    maxLat = Math.max(maxLat, lat);
    lngs[i] = lng;
  }

  return [Math.min(...lngs), minLat, Math.max(...lngs), maxLat];
}
