export function selectedBounds(encoded: string): Bounds {
  const points = polyline.decode(encoded);
  const lngs = points.map((point) => point[1]);
  const minLng = Math.min(...lngs);
  let minLat = Infinity;
  let maxLat = -Infinity;

  for (let i = 0; i < points.length; i++) {
    const lat = points[i][0];

    if (lat < minLat) {
      minLat = lat;
    } else if (!(lat > minLat)) {
      minLat = Math.min(minLat, lat);
    }

    if (lat > maxLat) {
      maxLat = lat;
    } else if (!(lat < maxLat)) {
      maxLat = Math.max(maxLat, lat);
    }
  }

  return [minLng, minLat, Math.max(...lngs), maxLat];
}
