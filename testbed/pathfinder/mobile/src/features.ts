// PathFinder's own map logic, copied from mobile/components/MapCanvas.maplibre.tsx at commit 91f6ff3.
// The code inside React hooks became plain functions. See ../../CHANGES.md for every edit.
import polyline from "@mapbox/polyline";
import { qualityColor } from "./theme.ts";
import type { RoadQualitySegment, RouteOption } from "./types.ts";

export type Position = [number, number];

export type LineFeature = {
  type: string;
  properties: { color: string; routeId?: string; width?: number };
  geometry: { type: string; coordinates: Position[] };
};

export type Bounds = [number, number, number, number];

export function feature(segment: RoadQualitySegment, routeId?: string, width?: number): LineFeature {
  return {
    type: "Feature",
    properties: { color: qualityColor(segment.road_quality), routeId, width },
    geometry: {
      type: "LineString",
      coordinates: polyline.decode(segment.encoded_polyline).map(([lat, lng]) => [lng, lat]),
    },
  };
}

export function nearbyFeatures(nearbySegments: RoadQualitySegment[]): LineFeature[] {
  return nearbySegments.map((segment) => feature(segment));
}

export function routeFeatures(routes: RouteOption[], selectedId: string | undefined): LineFeature[] {
  return routes.flatMap((route) => {
    const active = route.id === selectedId;
    const segments: RoadQualitySegment[] = route.quality_segments.length
      ? route.quality_segments
      : [{ encoded_polyline: route.encoded_polyline, road_quality: null, observation_count: 0, confidence: 0, status: "unknown" }];
    return segments.map((segment) => feature(segment, route.id, active ? 7 : 4));
  });
}

export function selectedBounds(encoded: string): Bounds {
  const points = polyline.decode(encoded);
  const lngs = points.map(([, lng]) => lng);
  const lats = points.map(([lat]) => lat);
  return [Math.min(...lngs), Math.min(...lats), Math.max(...lngs), Math.max(...lats)];
}
