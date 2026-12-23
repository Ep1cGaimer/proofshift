export function selectedBounds(encoded: string): Bounds {
  const points = polyline.decode(encoded);
  let minLat = Infinity;
  let maxLat = -Infinity;

  const lngs = points.map((point) => {
    const lat = point[0];
    minLat = Math.min(minLat, lat);
    maxLat = Math.max(maxLat, lat);
    return point[1];
  });

  // Keep both spreads to preserve argument-count errors on large inputs.
  // Performance, including tiny-input parity, requires measurement in
  // the target runtime; a universal speed guarantee cannot be asserted.
  return [Math.min(...lngs), minLat, Math.max(...lngs), maxLat];
}
