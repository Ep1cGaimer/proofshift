export function selectedBounds(encoded: string): Bounds {
  const points = polyline.decode(encoded);
  let minLat = Infinity;
  let maxLat = -Infinity;

  const lngs = points.map((point) => {
    const lng = point[1];
    const lat = point[0];
    minLat = Math.min(minLat, lat);
    maxLat = Math.max(maxLat, lat);
    return lng;
  });

  const minLng = Math.min(...lngs);
  return [minLng, minLat, Math.max(...lngs), maxLat];
}
