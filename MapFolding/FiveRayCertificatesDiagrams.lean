import MapFolding.RayDiagram

/-! Checked ray-diagram witnesses for the five-ray reduction. -/

namespace MapFolding.GluingCandidate.FiveRayCertificatesInternal

private def diagramOk (entry : List Junction × List RayDiagram.Run) : Bool :=
  (RayDiagram.word entry.2 == entry.1) && RayDiagram.check entry.2

private def diagrams0 : List (List Junction × List RayDiagram.Run) := [
  -- NENENENWN
  ⟨[.north, .east, .north, .east, .north, .east, .north, .west, .north],
    [⟨2, 4, 3, [(3, .north)]⟩, ⟨4, 1, 2, [(3, .north)]⟩, ⟨1, 5, 1, [(3, .north)]⟩, ⟨5, 0, 0, [(3, .north)]⟩, ⟨0, 6, 4, [(3, .north)]⟩]⟩,
  -- NENENENWS
  ⟨[.north, .east, .north, .east, .north, .east, .north, .west, .south],
    [⟨2, 4, 3, [(3, .north)]⟩, ⟨4, 1, 2, [(3, .north)]⟩, ⟨1, 5, 1, [(3, .north)]⟩, ⟨5, 0, 0, [(3, .north)]⟩, ⟨0, 7, 4, [(6, .south)]⟩]⟩,
  -- NENENESWS
  ⟨[.north, .east, .north, .east, .north, .east, .south, .west, .south],
    [⟨0, 4, 4, [(1, .north)]⟩, ⟨4, 2, 3, [(3, .north)]⟩, ⟨2, 8, 2, [(3, .north)]⟩, ⟨8, 5, 0, [(6, .south)]⟩, ⟨5, 7, 1, [(6, .south)]⟩]⟩,
  -- NENESENWN
  ⟨[.north, .east, .north, .east, .south, .east, .north, .west, .north],
    [⟨2, 8, 4, [(7, .north)]⟩, ⟨8, 0, 3, [(7, .north)]⟩, ⟨0, 6, 2, [(1, .south)]⟩, ⟨6, 3, 0, [(4, .north)]⟩, ⟨3, 5, 1, [(4, .north)]⟩]⟩,
  -- NENESESWN
  ⟨[.north, .east, .north, .east, .south, .east, .south, .west, .north],
    [⟨2, 6, 3, [(5, .north)]⟩, ⟨6, 1, 2, [(5, .north)]⟩, ⟨1, 4, 1, [(3, .south)]⟩, ⟨4, 0, 0, [(3, .south)]⟩, ⟨0, 7, 4, [(5, .north)]⟩]⟩,
  -- NENESESWS
  ⟨[.north, .east, .north, .east, .south, .east, .south, .west, .south],
    [⟨2, 6, 3, [(5, .north)]⟩, ⟨6, 1, 2, [(5, .north)]⟩, ⟨1, 4, 1, [(3, .south)]⟩, ⟨4, 0, 0, [(3, .south)]⟩, ⟨0, 8, 4, [(7, .south)]⟩]⟩,
  -- NENNWENEN
  ⟨[.north, .east, .north, .north, .west, .east, .north, .east, .north],
    [⟨2, 4, 2, [(3, .north)]⟩, ⟨4, 0, 1, [(3, .north), (1, .north)]⟩, ⟨0, 7, 4, []⟩, ⟨7, 5, 3, [(6, .north)]⟩, ⟨5, 8, 0, [(6, .north)]⟩]⟩,
  -- NENNWENES
  ⟨[.north, .east, .north, .north, .west, .east, .north, .east, .south],
    [⟨2, 4, 2, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north), (1, .north)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 5, 3, [(8, .north)]⟩, ⟨5, 7, 1, [(6, .south)]⟩]⟩,
  -- NENNWENWN
  ⟨[.north, .east, .north, .north, .west, .east, .north, .west, .north],
    [⟨2, 4, 3, [(3, .north)]⟩, ⟨4, 0, 2, [(3, .north), (1, .north)]⟩, ⟨0, 8, 4, []⟩, ⟨8, 5, 0, [(6, .north)]⟩, ⟨5, 7, 1, [(6, .north)]⟩]⟩,
  -- NENNWESEN
  ⟨[.north, .east, .north, .north, .west, .east, .south, .east, .north],
    [⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north), (1, .north)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 5, 3, [(8, .south)]⟩, ⟨5, 7, 2, [(6, .north)]⟩]⟩,
  -- NENNWESES
  ⟨[.north, .east, .north, .north, .west, .east, .south, .east, .south],
    [⟨2, 4, 3, [(3, .north)]⟩, ⟨4, 0, 2, [(3, .north), (1, .north)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 5, 1, [(8, .south)]⟩, ⟨5, 7, 0, [(6, .south)]⟩]⟩,
  -- NENNWESWS
  ⟨[.north, .east, .north, .north, .west, .east, .south, .west, .south],
    [⟨2, 4, 2, [(3, .north)]⟩, ⟨4, 0, 1, [(3, .north), (1, .north)]⟩, ⟨0, 8, 4, []⟩, ⟨8, 5, 0, [(6, .south)]⟩, ⟨5, 7, 3, [(6, .south)]⟩]⟩,
  -- NENNWNWEN
  ⟨[.north, .east, .north, .north, .west, .north, .west, .east, .north],
    [⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 3, 0, [(6, .north), (4, .north)]⟩, ⟨3, 9, 2, [(8, .north)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 2, 3, [(1, .north)]⟩]⟩,
  -- NENNWNWES
  ⟨[.north, .east, .north, .north, .west, .north, .west, .east, .south],
    [⟨0, 8, 4, [(7, .north)]⟩, ⟨8, 4, 0, [(7, .north), (5, .north)]⟩, ⟨4, 6, 2, [(5, .north)]⟩, ⟨6, 1, 3, []⟩, ⟨1, 3, 1, [(2, .south)]⟩]⟩,
  -- NENNWSWEN
  ⟨[.north, .east, .north, .north, .west, .south, .west, .east, .north],
    [⟨5, 7, 2, [(6, .north)]⟩, ⟨7, 3, 0, [(6, .north), (4, .north)]⟩, ⟨3, 9, 3, [(8, .south)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 2, 1, [(1, .north)]⟩]⟩,
  -- NENNWSWES
  ⟨[.north, .east, .north, .north, .west, .south, .west, .east, .south],
    [⟨5, 7, 2, [(6, .north)]⟩, ⟨7, 3, 1, [(6, .north), (4, .north)]⟩, ⟨3, 9, 3, [(8, .south)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 2, 0, [(1, .south)]⟩]⟩,
  -- NENSWENEN
  ⟨[.north, .east, .north, .south, .west, .east, .north, .east, .north],
    [⟨3, 5, 1, [(4, .north)]⟩, ⟨5, 0, 0, [(4, .north), (1, .south)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 2, 3, [(8, .north)]⟩, ⟨2, 7, 2, [(6, .north)]⟩]⟩,
  -- NENSWENES
  ⟨[.north, .east, .north, .south, .west, .east, .north, .east, .south],
    [⟨4, 7, 3, [(6, .north)]⟩, ⟨7, 0, 2, [(6, .north), (1, .south)]⟩, ⟨0, 8, 4, []⟩, ⟨8, 2, 1, [(6, .north)]⟩, ⟨2, 5, 0, [(3, .south)]⟩]⟩,
  -- NENSWENWN
  ⟨[.north, .east, .north, .south, .west, .east, .north, .west, .north],
    [⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north), (1, .south)]⟩, ⟨0, 8, 4, []⟩, ⟨8, 5, 2, [(6, .north)]⟩, ⟨5, 7, 3, [(6, .north)]⟩]⟩,
  -- NENSWESEN
  ⟨[.north, .east, .north, .south, .west, .east, .south, .east, .north],
    [⟨2, 4, 2, [(3, .north)]⟩, ⟨4, 0, 1, [(3, .north), (1, .south)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 5, 3, [(8, .south)]⟩, ⟨5, 7, 0, [(6, .north)]⟩]⟩,
  -- NENSWESES
  ⟨[.north, .east, .north, .south, .west, .east, .south, .east, .south],
    [⟨2, 6, 3, [(3, .north)]⟩, ⟨6, 0, 2, [(3, .north), (1, .south)]⟩, ⟨0, 7, 4, []⟩, ⟨7, 4, 1, [(5, .south)]⟩, ⟨4, 8, 0, [(5, .south)]⟩]⟩,
  -- NENSWESWS
  ⟨[.north, .east, .north, .south, .west, .east, .south, .west, .south],
    [⟨2, 4, 2, [(3, .north)]⟩, ⟨4, 0, 1, [(3, .north), (1, .south)]⟩, ⟨0, 8, 4, []⟩, ⟨8, 5, 0, [(6, .south)]⟩, ⟨5, 7, 3, [(6, .south)]⟩]⟩,
  -- NENSWNWEN
  ⟨[.north, .east, .north, .south, .west, .north, .west, .east, .north],
    [⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 3, 0, [(6, .north), (4, .south)]⟩, ⟨3, 9, 2, [(8, .north)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 2, 3, [(1, .north)]⟩]⟩,
  -- NENSWNWES
  ⟨[.north, .east, .north, .south, .west, .north, .west, .east, .south],
    [⟨5, 7, 2, [(6, .north)]⟩, ⟨7, 3, 1, [(6, .north), (4, .south)]⟩, ⟨3, 9, 3, [(8, .north)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 2, 0, [(1, .south)]⟩]⟩,
  -- NENSWSWEN
  ⟨[.north, .east, .north, .south, .west, .south, .west, .east, .north],
    [⟨2, 8, 4, [(7, .north)]⟩, ⟨8, 3, 0, [(7, .north), (5, .south)]⟩, ⟨3, 6, 1, [(5, .south)]⟩, ⟨6, 0, 3, []⟩, ⟨0, 4, 2, [(1, .north)]⟩]⟩,
  -- NENSWSWES
  ⟨[.north, .east, .north, .south, .west, .south, .west, .east, .south],
    [⟨0, 9, 4, [(1, .north)]⟩, ⟨9, 5, 0, [(8, .north), (6, .south)]⟩, ⟨5, 7, 2, [(6, .south)]⟩, ⟨7, 2, 3, []⟩, ⟨2, 4, 1, [(3, .south)]⟩]⟩,
  -- NENWENENN
  ⟨[.north, .east, .north, .west, .east, .north, .east, .north, .north],
    [⟨1, 3, 3, [(2, .north)]⟩, ⟨3, 0, 2, [(2, .north)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 4, 1, [(8, .north)]⟩, ⟨4, 7, 0, [(5, .north), (6, .north)]⟩]⟩,
  -- NENWENENS
  ⟨[.north, .east, .north, .west, .east, .north, .east, .north, .south],
    [⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 1, [(2, .north)]⟩, ⟨0, 6, 4, []⟩, ⟨6, 4, 3, [(5, .north)]⟩, ⟨4, 8, 0, [(5, .north), (7, .south)]⟩]⟩,
  -- NENWENESN
  ⟨[.north, .east, .north, .west, .east, .north, .east, .south, .north],
    [⟨1, 3, 3, [(2, .north)]⟩, ⟨3, 0, 2, [(2, .north)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 4, 1, [(8, .north)]⟩, ⟨4, 7, 0, [(5, .south), (6, .north)]⟩]⟩,
  -- NENWENESS
  ⟨[.north, .east, .north, .west, .east, .north, .east, .south, .south],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 4, 3, [(8, .north)]⟩, ⟨4, 7, 2, [(5, .south), (6, .south)]⟩]⟩,
  -- NENWENNEN
  ⟨[.north, .east, .north, .west, .east, .north, .north, .east, .north],
    [⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 1, [(2, .north)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 4, 3, [(8, .north), (7, .north)]⟩, ⟨4, 6, 0, [(5, .north)]⟩]⟩,
  -- NENWENNES
  ⟨[.north, .east, .north, .west, .east, .north, .north, .east, .south],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 4, 3, [(8, .north), (7, .north)]⟩, ⟨4, 6, 2, [(5, .south)]⟩]⟩,
  -- NENWENSEN
  ⟨[.north, .east, .north, .west, .east, .north, .south, .east, .north],
    [⟨2, 5, 2, [(3, .north)]⟩, ⟨5, 0, 0, [(3, .north)]⟩, ⟨0, 8, 4, []⟩, ⟨8, 1, 3, [(7, .north), (6, .south)]⟩, ⟨1, 4, 1, [(3, .north)]⟩]⟩,
  -- NENWENSES
  ⟨[.north, .east, .north, .west, .east, .north, .south, .east, .south],
    [⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 1, [(2, .north)]⟩, ⟨0, 8, 4, []⟩, ⟨8, 4, 3, [(7, .north), (5, .south)]⟩, ⟨4, 6, 0, [(5, .south)]⟩]⟩,
  -- NENWESENN
  ⟨[.north, .east, .north, .west, .east, .south, .east, .north, .north],
    [⟨1, 3, 3, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 4, 2, [(8, .south)]⟩, ⟨4, 7, 1, [(5, .north), (6, .north)]⟩]⟩,
  -- NENWESENS
  ⟨[.north, .east, .north, .west, .east, .south, .east, .north, .south],
    [⟨1, 3, 3, [(2, .north)]⟩, ⟨3, 0, 2, [(2, .north)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 4, 1, [(8, .south)]⟩, ⟨4, 7, 0, [(5, .north), (6, .south)]⟩]⟩,
  -- NENWESESN
  ⟨[.north, .east, .north, .west, .east, .south, .east, .south, .north],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 6, 4, []⟩, ⟨6, 4, 3, [(5, .south)]⟩, ⟨4, 8, 2, [(5, .south), (7, .north)]⟩]⟩,
  -- NENWESESS
  ⟨[.north, .east, .north, .west, .east, .south, .east, .south, .south],
    [⟨1, 6, 3, [(2, .north)]⟩, ⟨6, 0, 2, [(2, .north)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 3, 1, [(8, .south)]⟩, ⟨3, 7, 0, [(4, .south), (5, .south)]⟩]⟩,
  -- NENWESNEN
  ⟨[.north, .east, .north, .west, .east, .south, .north, .east, .north],
    [⟨1, 4, 1, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north)]⟩, ⟨0, 8, 4, []⟩, ⟨8, 2, 3, [(7, .south), (5, .north)]⟩, ⟨2, 6, 2, [(5, .north)]⟩]⟩,
  -- NENWESNES
  ⟨[.north, .east, .north, .west, .east, .south, .north, .east, .south],
    [⟨1, 7, 3, [(2, .north)]⟩, ⟨7, 0, 2, [(2, .north)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 3, 1, [(8, .south), (6, .north)]⟩, ⟨3, 5, 0, [(4, .south)]⟩]⟩,
  -- NENWESNWS
  ⟨[.north, .east, .north, .west, .east, .south, .north, .west, .south],
    [⟨2, 4, 2, [(3, .north)]⟩, ⟨4, 1, 1, [(3, .north)]⟩, ⟨1, 6, 3, []⟩, ⟨6, 0, 0, [(5, .south), (3, .north)]⟩, ⟨0, 8, 4, [(7, .south)]⟩]⟩,
  -- NENWESSEN
  ⟨[.north, .east, .north, .west, .east, .south, .south, .east, .north],
    [⟨1, 3, 3, [(2, .north)]⟩, ⟨3, 0, 2, [(2, .north)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 4, 1, [(8, .south), (7, .south)]⟩, ⟨4, 6, 0, [(5, .north)]⟩]⟩,
  -- NENWESSES
  ⟨[.north, .east, .north, .west, .east, .south, .south, .east, .south],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 9, 4, []⟩, ⟨9, 4, 3, [(8, .south), (7, .south)]⟩, ⟨4, 6, 2, [(5, .south)]⟩]⟩,
  -- NENWNENEN
  ⟨[.north, .east, .north, .west, .north, .east, .north, .east, .north],
    [⟨2, 4, 3, [(3, .north)]⟩, ⟨4, 1, 2, [(3, .north)]⟩, ⟨1, 5, 4, [(3, .north)]⟩, ⟨5, 0, 1, [(3, .north)]⟩, ⟨0, 6, 0, [(3, .north)]⟩]⟩,
  -- NENWNENES
  ⟨[.north, .east, .north, .west, .north, .east, .north, .east, .south],
    [⟨1, 3, 3, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 9, 4, [(4, .north)]⟩, ⟨9, 5, 2, [(8, .north)]⟩, ⟨5, 7, 1, [(6, .south)]⟩]⟩,
  -- NENWNENWN
  ⟨[.north, .east, .north, .west, .north, .east, .north, .west, .north],
    [⟨2, 4, 2, [(3, .north)]⟩, ⟨4, 1, 1, [(3, .north)]⟩, ⟨1, 5, 3, [(3, .north)]⟩, ⟨5, 0, 0, [(3, .north)]⟩, ⟨0, 7, 4, [(6, .north)]⟩]⟩,
  -- NENWNENWS
  ⟨[.north, .east, .north, .west, .north, .east, .north, .west, .south],
    [⟨2, 4, 2, [(3, .north)]⟩, ⟨4, 1, 1, [(3, .north)]⟩, ⟨1, 5, 3, [(3, .north)]⟩, ⟨5, 0, 0, [(3, .north)]⟩, ⟨0, 7, 4, [(6, .south)]⟩]⟩,
  -- NENWNESEN
  ⟨[.north, .east, .north, .west, .north, .east, .south, .east, .north],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 9, 4, [(4, .north)]⟩, ⟨9, 5, 3, [(8, .south)]⟩, ⟨5, 7, 2, [(6, .north)]⟩]⟩,
  -- NENWNESES
  ⟨[.north, .east, .north, .west, .north, .east, .south, .east, .south],
    [⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 8, 4, [(4, .north)]⟩, ⟨8, 5, 3, [(6, .south)]⟩, ⟨5, 7, 1, [(6, .south)]⟩]⟩,
  -- NENWNESWS
  ⟨[.north, .east, .north, .west, .north, .east, .south, .west, .south],
    [⟨1, 5, 3, [(2, .north)]⟩, ⟨5, 0, 2, [(2, .north)]⟩, ⟨0, 7, 4, [(2, .north)]⟩, ⟨7, 3, 0, [(4, .south)]⟩, ⟨3, 6, 1, [(4, .south)]⟩]⟩,
  -- NENWNNWEN
  ⟨[.north, .east, .north, .west, .north, .north, .west, .east, .north],
    [⟨4, 6, 2, [(5, .north)]⟩, ⟨6, 3, 1, [(5, .north)]⟩, ⟨3, 9, 3, [(7, .north), (8, .north)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 2, 0, [(1, .north)]⟩]⟩,
  -- NENWNNWES
  ⟨[.north, .east, .north, .west, .north, .north, .west, .east, .south],
    [⟨3, 5, 1, [(4, .north)]⟩, ⟨5, 2, 0, [(4, .north)]⟩, ⟨2, 9, 2, [(6, .north), (8, .north)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 7, 3, [(1, .south)]⟩]⟩,
  -- NENWNSWEN
  ⟨[.north, .east, .north, .west, .north, .south, .west, .east, .north],
    [⟨4, 6, 1, [(5, .north)]⟩, ⟨6, 3, 0, [(5, .north)]⟩, ⟨3, 8, 3, [(5, .north), (7, .south)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 2, 2, [(1, .north)]⟩]⟩,
  -- NENWNSWES
  ⟨[.north, .east, .north, .west, .north, .south, .west, .east, .south],
    [⟨4, 6, 1, [(5, .north)]⟩, ⟨6, 3, 0, [(5, .north)]⟩, ⟨3, 8, 3, [(5, .north), (7, .south)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 2, 2, [(1, .south)]⟩]⟩,
  -- NENWNWENN
  ⟨[.north, .east, .north, .west, .north, .west, .east, .north, .north],
    [⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 4, 0, [(6, .north)]⟩, ⟨4, 9, 2, [(8, .north)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 3, 3, [(1, .north), (2, .north)]⟩]⟩,
  -- NENWNWENS
  ⟨[.north, .east, .north, .west, .north, .west, .east, .north, .south],
    [⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 4, 0, [(6, .north)]⟩, ⟨4, 9, 3, [(8, .north)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 3, 2, [(1, .north), (2, .south)]⟩]⟩,
  -- NENWNWESN
  ⟨[.north, .east, .north, .west, .north, .west, .east, .south, .north],
    [⟨3, 5, 2, [(4, .north)]⟩, ⟨5, 2, 1, [(4, .north)]⟩, ⟨2, 6, 3, [(4, .north)]⟩, ⟨6, 0, 4, []⟩, ⟨0, 7, 0, [(1, .south), (4, .north)]⟩]⟩,
  -- NENWNWESS
  ⟨[.north, .east, .north, .west, .north, .west, .east, .south, .south],
    [⟨4, 7, 2, [(6, .north)]⟩, ⟨7, 2, 1, [(6, .north)]⟩, ⟨2, 9, 3, [(8, .north)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 5, 0, [(1, .south), (3, .south)]⟩]⟩,
  -- NENWNWNEN
  ⟨[.north, .east, .north, .west, .north, .west, .north, .east, .north],
    [⟨0, 7, 4, [(1, .north)]⟩, ⟨7, 3, 1, [(4, .north)]⟩, ⟨3, 5, 2, [(4, .north)]⟩, ⟨5, 2, 3, [(4, .north)]⟩, ⟨2, 6, 0, [(4, .north)]⟩]⟩,
  -- NENWNWNES
  ⟨[.north, .east, .north, .west, .north, .west, .north, .east, .south],
    [⟨0, 9, 4, [(1, .north)]⟩, ⟨9, 6, 0, [(7, .north)]⟩, ⟨6, 8, 2, [(7, .north)]⟩, ⟨8, 2, 3, [(5, .north)]⟩, ⟨2, 4, 1, [(3, .south)]⟩]⟩,
  -- NENWNWNWS
  ⟨[.north, .east, .north, .west, .north, .west, .north, .west, .south],
    [⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 1, 0, [(3, .north)]⟩, ⟨1, 5, 2, [(3, .north)]⟩, ⟨5, 0, 3, [(3, .north)]⟩, ⟨0, 7, 4, [(6, .south)]⟩]⟩,
  -- NENWNWSEN
  ⟨[.north, .east, .north, .west, .north, .west, .south, .east, .north],
    [⟨0, 9, 4, [(1, .north)]⟩, ⟨9, 6, 0, [(7, .north)]⟩, ⟨6, 8, 1, [(7, .north)]⟩, ⟨8, 2, 3, [(5, .south)]⟩, ⟨2, 4, 2, [(3, .north)]⟩]⟩,
  -- NENWNWSES
  ⟨[.north, .east, .north, .west, .north, .west, .south, .east, .south],
    [⟨4, 7, 1, [(5, .north)]⟩, ⟨7, 3, 0, [(5, .north)]⟩, ⟨3, 6, 3, [(5, .north)]⟩, ⟨6, 0, 4, [(1, .south)]⟩, ⟨0, 2, 2, [(1, .south)]⟩]⟩,
  -- NENWNWSWN
  ⟨[.north, .east, .north, .west, .north, .west, .south, .west, .north],
    [⟨3, 5, 1, [(4, .north)]⟩, ⟨5, 2, 0, [(4, .north)]⟩, ⟨2, 6, 2, [(4, .north)]⟩, ⟨6, 0, 3, [(1, .south)]⟩, ⟨0, 8, 4, [(7, .north)]⟩]⟩,
  -- NENWSENEN
  ⟨[.north, .east, .north, .west, .south, .east, .north, .east, .north],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 7, 4, [(4, .south)]⟩, ⟨7, 5, 3, [(6, .north)]⟩, ⟨5, 8, 2, [(6, .north)]⟩]⟩,
  -- NENWSENES
  ⟨[.north, .east, .north, .west, .south, .east, .north, .east, .south],
    [⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 1, [(2, .north)]⟩, ⟨0, 9, 4, [(4, .south)]⟩, ⟨9, 5, 3, [(8, .north)]⟩, ⟨5, 7, 0, [(6, .south)]⟩]⟩,
  -- NENWSENWN
  ⟨[.north, .east, .north, .west, .south, .east, .north, .west, .north],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 8, 4, [(4, .south)]⟩, ⟨8, 5, 2, [(6, .north)]⟩, ⟨5, 7, 3, [(6, .north)]⟩]⟩,
  -- NENWSESEN
  ⟨[.north, .east, .north, .west, .south, .east, .south, .east, .north],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 9, 4, [(4, .south)]⟩, ⟨9, 5, 3, [(8, .south)]⟩, ⟨5, 7, 2, [(6, .north)]⟩]⟩,
  -- NENWSESES
  ⟨[.north, .east, .north, .west, .south, .east, .south, .east, .south],
    [⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 1, [(2, .north)]⟩, ⟨0, 8, 4, [(7, .south)]⟩, ⟨8, 4, 3, [(7, .south)]⟩, ⟨4, 6, 0, [(5, .south)]⟩]⟩,
  -- NENWSNWEN
  ⟨[.north, .east, .north, .west, .south, .north, .west, .east, .north],
    [⟨2, 4, 2, [(3, .north)]⟩, ⟨4, 1, 1, [(3, .north)]⟩, ⟨1, 8, 3, [(6, .south), (7, .north)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 5, 0, [(3, .north)]⟩]⟩,
  -- NENWSNWES
  ⟨[.north, .east, .north, .west, .south, .north, .west, .east, .south],
    [⟨4, 6, 2, [(5, .north)]⟩, ⟨6, 3, 1, [(5, .north)]⟩, ⟨3, 9, 3, [(7, .south), (8, .north)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 2, 0, [(1, .south)]⟩]⟩,
  -- NENWSSWEN
  ⟨[.north, .east, .north, .west, .south, .south, .west, .east, .north],
    [⟨4, 6, 2, [(5, .north)]⟩, ⟨6, 3, 1, [(5, .north)]⟩, ⟨3, 9, 3, [(7, .south), (8, .south)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 2, 0, [(1, .north)]⟩]⟩
  ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem diagrams0_checked : diagrams0.all diagramOk = true := by
  decide +kernel

private def diagrams1 : List (List Junction × List RayDiagram.Run) := [
  -- NENWSSWES
  ⟨[.north, .east, .north, .west, .south, .south, .west, .east, .south],
    [⟨4, 6, 1, [(5, .north)]⟩, ⟨6, 3, 0, [(5, .north)]⟩, ⟨3, 9, 3, [(7, .south), (8, .south)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 2, 2, [(1, .south)]⟩]⟩,
  -- NENWSWENN
  ⟨[.north, .east, .north, .west, .south, .west, .east, .north, .north],
    [⟨3, 7, 2, [(6, .north)]⟩, ⟨7, 2, 1, [(6, .north)]⟩, ⟨2, 9, 3, [(8, .south)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 5, 0, [(1, .north), (4, .north)]⟩]⟩,
  -- NENWSWENS
  ⟨[.north, .east, .north, .west, .south, .west, .east, .north, .south],
    [⟨5, 7, 2, [(6, .north)]⟩, ⟨7, 4, 0, [(6, .north)]⟩, ⟨4, 9, 3, [(8, .south)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 3, 1, [(1, .north), (2, .south)]⟩]⟩,
  -- NENWSWESN
  ⟨[.north, .east, .north, .west, .south, .west, .east, .south, .north],
    [⟨5, 7, 2, [(6, .north)]⟩, ⟨7, 4, 0, [(6, .north)]⟩, ⟨4, 9, 3, [(8, .south)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 3, 1, [(1, .south), (2, .north)]⟩]⟩,
  -- NENWSWESS
  ⟨[.north, .east, .north, .west, .south, .west, .east, .south, .south],
    [⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 4, 0, [(6, .north)]⟩, ⟨4, 9, 3, [(8, .south)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 3, 2, [(1, .south), (2, .south)]⟩]⟩,
  -- NENWSWNEN
  ⟨[.north, .east, .north, .west, .south, .west, .north, .east, .north],
    [⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 4, 0, [(6, .north)]⟩, ⟨4, 9, 2, [(8, .south)]⟩, ⟨9, 0, 4, [(3, .north)]⟩, ⟨0, 2, 3, [(1, .north)]⟩]⟩,
  -- NENWSWNES
  ⟨[.north, .east, .north, .west, .south, .west, .north, .east, .south],
    [⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 4, 0, [(6, .north)]⟩, ⟨4, 9, 2, [(8, .south)]⟩, ⟨9, 0, 4, [(3, .north)]⟩, ⟨0, 2, 3, [(1, .south)]⟩]⟩,
  -- NENWSWNWS
  ⟨[.north, .east, .north, .west, .south, .west, .north, .west, .south],
    [⟨3, 5, 1, [(4, .north)]⟩, ⟨5, 2, 0, [(4, .north)]⟩, ⟨2, 7, 2, [(6, .south)]⟩, ⟨7, 0, 3, [(1, .north)]⟩, ⟨0, 9, 4, [(8, .south)]⟩]⟩,
  -- NENWSWSEN
  ⟨[.north, .east, .north, .west, .south, .west, .south, .east, .north],
    [⟨2, 4, 2, [(3, .north)]⟩, ⟨4, 1, 1, [(3, .north)]⟩, ⟨1, 7, 3, [(6, .south)]⟩, ⟨7, 0, 4, [(6, .south)]⟩, ⟨0, 5, 0, [(3, .north)]⟩]⟩,
  -- NENWSWSES
  ⟨[.north, .east, .north, .west, .south, .west, .south, .east, .south],
    [⟨4, 6, 2, [(5, .north)]⟩, ⟨6, 3, 0, [(5, .north)]⟩, ⟨3, 8, 3, [(7, .south)]⟩, ⟨8, 0, 4, [(7, .south)]⟩, ⟨0, 2, 1, [(1, .south)]⟩]⟩,
  -- NENWSWSWN
  ⟨[.north, .east, .north, .west, .south, .west, .south, .west, .north],
    [⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 1, 0, [(3, .north)]⟩, ⟨1, 6, 2, [(5, .south)]⟩, ⟨6, 0, 3, [(5, .south)]⟩, ⟨0, 8, 4, [(7, .north)]⟩]⟩,
  -- NESENENWS
  ⟨[.north, .east, .south, .east, .north, .east, .north, .west, .south],
    [⟨0, 8, 4, [(1, .north)]⟩, ⟨8, 3, 2, [(6, .south)]⟩, ⟨3, 5, 1, [(4, .north)]⟩, ⟨5, 2, 0, [(4, .north)]⟩, ⟨2, 7, 3, [(6, .south)]⟩]⟩,
  -- NESNWESES
  ⟨[.north, .east, .south, .north, .west, .east, .south, .east, .south],
    [⟨0, 8, 4, [(1, .north)]⟩, ⟨8, 2, 0, [(5, .south), (3, .north)]⟩, ⟨2, 6, 3, []⟩, ⟨6, 4, 2, [(5, .south)]⟩, ⟨4, 7, 1, [(5, .south)]⟩]⟩,
  -- NESNWNWEN
  ⟨[.north, .east, .south, .north, .west, .north, .west, .east, .north],
    [⟨0, 9, 4, [(1, .north)]⟩, ⟨9, 5, 0, [(8, .south), (6, .north)]⟩, ⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 2, 3, []⟩, ⟨2, 4, 2, [(3, .north)]⟩]⟩,
  -- NESNWNWES
  ⟨[.north, .east, .south, .north, .west, .north, .west, .east, .south],
    [⟨0, 9, 4, [(1, .north)]⟩, ⟨9, 5, 0, [(8, .south), (6, .north)]⟩, ⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 2, 3, []⟩, ⟨2, 4, 2, [(3, .south)]⟩]⟩,
  -- NESSWSWEN
  ⟨[.north, .east, .south, .south, .west, .south, .west, .east, .north],
    [⟨0, 9, 4, [(1, .north)]⟩, ⟨9, 4, 1, [(8, .south), (6, .south)]⟩, ⟨4, 7, 2, [(6, .south)]⟩, ⟨7, 2, 3, []⟩, ⟨2, 5, 0, [(3, .north)]⟩]⟩,
  -- NESSWSWES
  ⟨[.north, .east, .south, .south, .west, .south, .west, .east, .south],
    [⟨0, 9, 4, [(1, .north)]⟩, ⟨9, 5, 0, [(8, .south), (6, .south)]⟩, ⟨5, 7, 1, [(6, .south)]⟩, ⟨7, 2, 3, []⟩, ⟨2, 4, 2, [(3, .south)]⟩]⟩,
  -- NESWSESES
  ⟨[.north, .east, .south, .west, .south, .east, .south, .east, .south],
    [⟨0, 7, 4, [(1, .north)]⟩, ⟨7, 2, 0, [(4, .south)]⟩, ⟨2, 6, 3, [(4, .south)]⟩, ⟨6, 3, 2, [(4, .south)]⟩, ⟨3, 5, 1, [(4, .south)]⟩]⟩,
  -- NESWSWENN
  ⟨[.north, .east, .south, .west, .south, .west, .east, .north, .north],
    [⟨0, 9, 4, [(1, .north)]⟩, ⟨9, 4, 1, [(7, .south)]⟩, ⟨4, 8, 2, [(7, .south)]⟩, ⟨8, 2, 3, []⟩, ⟨2, 6, 0, [(3, .north), (5, .north)]⟩]⟩,
  -- NESWSWENS
  ⟨[.north, .east, .south, .west, .south, .west, .east, .north, .south],
    [⟨0, 9, 4, [(1, .north)]⟩, ⟨9, 6, 0, [(7, .south)]⟩, ⟨6, 8, 1, [(7, .south)]⟩, ⟨8, 2, 3, []⟩, ⟨2, 5, 2, [(3, .north), (4, .south)]⟩]⟩,
  -- NESWSWESN
  ⟨[.north, .east, .south, .west, .south, .west, .east, .south, .north],
    [⟨0, 9, 4, [(1, .north)]⟩, ⟨9, 5, 0, [(6, .south)]⟩, ⟨5, 8, 1, [(6, .south)]⟩, ⟨8, 2, 3, []⟩, ⟨2, 7, 2, [(3, .south), (4, .north)]⟩]⟩,
  -- NESWSWESS
  ⟨[.north, .east, .south, .west, .south, .west, .east, .south, .south],
    [⟨0, 9, 4, [(1, .north)]⟩, ⟨9, 6, 0, [(7, .south)]⟩, ⟨6, 8, 2, [(7, .south)]⟩, ⟨8, 2, 3, []⟩, ⟨2, 5, 1, [(3, .south), (4, .south)]⟩]⟩,
  -- NESWSWNEN
  ⟨[.north, .east, .south, .west, .south, .west, .north, .east, .north],
    [⟨0, 8, 4, [(1, .north)]⟩, ⟨8, 5, 0, [(6, .south)]⟩, ⟨5, 7, 2, [(6, .south)]⟩, ⟨7, 2, 3, [(3, .north)]⟩, ⟨2, 4, 1, [(3, .north)]⟩]⟩,
  -- NESWSWNES
  ⟨[.north, .east, .south, .west, .south, .west, .north, .east, .south],
    [⟨0, 9, 4, [(1, .north)]⟩, ⟨9, 6, 0, [(7, .south)]⟩, ⟨6, 8, 1, [(7, .south)]⟩, ⟨8, 2, 3, [(5, .north)]⟩, ⟨2, 4, 2, [(3, .south)]⟩]⟩,
  -- NESWSWSEN
  ⟨[.north, .east, .south, .west, .south, .west, .south, .east, .north],
    [⟨0, 9, 4, [(1, .north)]⟩, ⟨9, 6, 1, [(7, .south)]⟩, ⟨6, 8, 2, [(7, .south)]⟩, ⟨8, 2, 3, [(5, .south)]⟩, ⟨2, 4, 0, [(3, .north)]⟩]⟩,
  -- NESWSWSES
  ⟨[.north, .east, .south, .west, .south, .west, .south, .east, .south],
    [⟨0, 6, 4, [(1, .north)]⟩, ⟨6, 3, 1, [(4, .south)]⟩, ⟨3, 5, 2, [(4, .south)]⟩, ⟨5, 2, 3, [(4, .south)]⟩, ⟨2, 7, 0, [(4, .south)]⟩]⟩,
  -- NNENWNWEN
  ⟨[.north, .north, .east, .north, .west, .north, .west, .east, .north],
    [⟨0, 9, 4, [(1, .north), (2, .north)]⟩, ⟨9, 6, 0, [(7, .north)]⟩, ⟨6, 8, 1, [(7, .north)]⟩, ⟨8, 3, 3, []⟩, ⟨3, 5, 2, [(4, .north)]⟩]⟩,
  -- NNENWNWES
  ⟨[.north, .north, .east, .north, .west, .north, .west, .east, .south],
    [⟨0, 9, 4, [(1, .north), (2, .north)]⟩, ⟨9, 6, 0, [(7, .north)]⟩, ⟨6, 8, 2, [(7, .north)]⟩, ⟨8, 3, 3, []⟩, ⟨3, 5, 1, [(4, .south)]⟩]⟩,
  -- NNESWSWEN
  ⟨[.north, .north, .east, .south, .west, .south, .west, .east, .north],
    [⟨0, 9, 4, [(1, .north), (2, .north)]⟩, ⟨9, 6, 0, [(7, .south)]⟩, ⟨6, 8, 2, [(7, .south)]⟩, ⟨8, 3, 3, []⟩, ⟨3, 5, 1, [(4, .north)]⟩]⟩,
  -- NNESWSWES
  ⟨[.north, .north, .east, .south, .west, .south, .west, .east, .south],
    [⟨0, 9, 4, [(1, .north), (2, .north)]⟩, ⟨9, 6, 0, [(7, .south)]⟩, ⟨6, 8, 1, [(7, .south)]⟩, ⟨8, 3, 3, []⟩, ⟨3, 5, 2, [(4, .south)]⟩]⟩,
  -- NNWENSWEN
  ⟨[.north, .north, .west, .east, .north, .south, .west, .east, .north],
    [⟨5, 9, 0, [(6, .north), (7, .north)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 8, 1, [(2, .north), (4, .south)]⟩, ⟨8, 1, 3, []⟩, ⟨1, 3, 2, [(2, .north)]⟩]⟩,
  -- NNWENWNEN
  ⟨[.north, .north, .west, .east, .north, .west, .north, .east, .north],
    [⟨5, 8, 1, [(6, .north), (7, .north)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 4, 0, [(2, .north)]⟩, ⟨4, 1, 3, [(2, .north)]⟩, ⟨1, 3, 2, [(2, .north)]⟩]⟩,
  -- NNWESNWES
  ⟨[.north, .north, .west, .east, .south, .north, .west, .east, .south],
    [⟨3, 8, 0, [(4, .north), (6, .north)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 7, 1, [(2, .south), (6, .north)]⟩, ⟨7, 1, 3, []⟩, ⟨1, 5, 2, [(2, .south)]⟩]⟩,
  -- NNWESWSES
  ⟨[.north, .north, .west, .east, .south, .west, .south, .east, .south],
    [⟨5, 8, 1, [(6, .north), (7, .north)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 4, 0, [(2, .south)]⟩, ⟨4, 1, 3, [(2, .south)]⟩, ⟨1, 3, 2, [(2, .south)]⟩]⟩,
  -- NSENWNWEN
  ⟨[.north, .south, .east, .north, .west, .north, .west, .east, .north],
    [⟨0, 9, 4, [(1, .north), (2, .south)]⟩, ⟨9, 6, 0, [(7, .north)]⟩, ⟨6, 8, 2, [(7, .north)]⟩, ⟨8, 3, 3, []⟩, ⟨3, 5, 1, [(4, .north)]⟩]⟩,
  -- NSENWNWES
  ⟨[.north, .south, .east, .north, .west, .north, .west, .east, .south],
    [⟨0, 9, 4, [(1, .north), (2, .south)]⟩, ⟨9, 6, 0, [(7, .north)]⟩, ⟨6, 8, 2, [(7, .north)]⟩, ⟨8, 3, 3, []⟩, ⟨3, 5, 1, [(4, .south)]⟩]⟩,
  -- NSESWSWEN
  ⟨[.north, .south, .east, .south, .west, .south, .west, .east, .north],
    [⟨0, 9, 4, [(1, .north), (2, .south)]⟩, ⟨9, 5, 0, [(7, .south)]⟩, ⟨5, 8, 1, [(7, .south)]⟩, ⟨8, 3, 3, []⟩, ⟨3, 6, 2, [(4, .north)]⟩]⟩,
  -- NSESWSWES
  ⟨[.north, .south, .east, .south, .west, .south, .west, .east, .south],
    [⟨0, 9, 4, [(1, .north), (2, .south)]⟩, ⟨9, 6, 1, [(7, .south)]⟩, ⟨6, 8, 2, [(7, .south)]⟩, ⟨8, 3, 3, []⟩, ⟨3, 5, 0, [(4, .south)]⟩]⟩,
  -- NSWENSWEN
  ⟨[.north, .south, .west, .east, .north, .south, .west, .east, .north],
    [⟨3, 7, 2, [(5, .north), (6, .south)]⟩, ⟨7, 1, 3, []⟩, ⟨1, 8, 1, [(5, .north), (6, .south)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 4, 0, [(2, .north)]⟩]⟩,
  -- NSWENSWES
  ⟨[.north, .south, .west, .east, .north, .south, .west, .east, .south],
    [⟨4, 7, 2, [(5, .north), (6, .south)]⟩, ⟨7, 3, 3, []⟩, ⟨3, 8, 0, [(5, .north), (6, .south)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 2, 1, [(1, .south)]⟩]⟩,
  -- NSWENWNEN
  ⟨[.north, .south, .west, .east, .north, .west, .north, .east, .north],
    [⟨3, 8, 0, [(4, .north), (7, .south)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 6, 1, [(2, .north)]⟩, ⟨6, 1, 3, [(2, .north)]⟩, ⟨1, 5, 2, [(2, .north)]⟩]⟩,
  -- NSWESNWES
  ⟨[.north, .south, .west, .east, .south, .north, .west, .east, .south],
    [⟨6, 9, 1, [(7, .north), (8, .south)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 5, 0, [(2, .south), (4, .north)]⟩, ⟨5, 1, 3, []⟩, ⟨1, 3, 2, [(2, .south)]⟩]⟩,
  -- NSWESWSES
  ⟨[.north, .south, .west, .east, .south, .west, .south, .east, .south],
    [⟨5, 8, 1, [(6, .north), (7, .south)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 4, 0, [(2, .south)]⟩, ⟨4, 1, 3, [(2, .south)]⟩, ⟨1, 3, 2, [(2, .south)]⟩]⟩,
  -- NWENNSWEN
  ⟨[.north, .west, .east, .north, .north, .south, .west, .east, .north],
    [⟨7, 9, 1, [(8, .north)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 6, 0, [(1, .north), (3, .north), (5, .south)]⟩, ⟨6, 2, 3, []⟩, ⟨2, 4, 2, [(3, .north)]⟩]⟩,
  -- NWENNWNEN
  ⟨[.north, .west, .east, .north, .north, .west, .north, .east, .north],
    [⟨6, 8, 1, [(7, .north)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 5, 0, [(1, .north), (3, .north)]⟩, ⟨5, 2, 3, [(3, .north)]⟩, ⟨2, 4, 2, [(3, .north)]⟩]⟩,
  -- NWENSNWES
  ⟨[.north, .west, .east, .north, .south, .north, .west, .east, .south],
    [⟨7, 9, 1, [(8, .north)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 6, 0, [(1, .north), (3, .south), (5, .north)]⟩, ⟨6, 2, 3, []⟩, ⟨2, 4, 2, [(3, .south)]⟩]⟩,
  -- NWENSWSES
  ⟨[.north, .west, .east, .north, .south, .west, .south, .east, .south],
    [⟨4, 8, 0, [(5, .north)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 7, 1, [(1, .north), (3, .south)]⟩, ⟨7, 2, 3, [(3, .south)]⟩, ⟨2, 6, 2, [(3, .south)]⟩]⟩,
  -- NWESNNWES
  ⟨[.north, .west, .east, .south, .north, .north, .west, .east, .south],
    [⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 3, 2, []⟩, ⟨3, 9, 0, [(4, .south), (6, .north), (8, .north)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 2, 3, [(1, .south)]⟩]⟩,
  -- NWESNSWEN
  ⟨[.north, .west, .east, .south, .north, .south, .west, .east, .north],
    [⟨5, 7, 2, [(6, .north)]⟩, ⟨7, 2, 3, []⟩, ⟨2, 9, 1, [(4, .south), (6, .north), (8, .south)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 3, 0, [(1, .north)]⟩]⟩,
  -- NWESNWNEN
  ⟨[.north, .west, .east, .south, .north, .west, .north, .east, .north],
    [⟨6, 8, 2, [(7, .north)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 5, 0, [(1, .south), (3, .north)]⟩, ⟨5, 2, 3, [(3, .north)]⟩, ⟨2, 4, 1, [(3, .north)]⟩]⟩,
  -- NWESNWNES
  ⟨[.north, .west, .east, .south, .north, .west, .north, .east, .south],
    [⟨6, 8, 2, [(7, .north)]⟩, ⟨8, 4, 3, []⟩, ⟨4, 9, 1, [(5, .south), (7, .north)]⟩, ⟨9, 0, 4, [(3, .north)]⟩, ⟨0, 2, 0, [(1, .south)]⟩]⟩,
  -- NWESNWSEN
  ⟨[.north, .west, .east, .south, .north, .west, .south, .east, .north],
    [⟨6, 8, 2, [(7, .north)]⟩, ⟨8, 4, 3, []⟩, ⟨4, 9, 0, [(5, .south), (7, .north)]⟩, ⟨9, 0, 4, [(3, .south)]⟩, ⟨0, 2, 1, [(1, .north)]⟩]⟩,
  -- NWESNWSES
  ⟨[.north, .west, .east, .south, .north, .west, .south, .east, .south],
    [⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 3, 2, []⟩, ⟨3, 8, 0, [(4, .south), (6, .north)]⟩, ⟨8, 0, 4, [(1, .south)]⟩, ⟨0, 2, 3, [(1, .south)]⟩]⟩,
  -- NWESSWSES
  ⟨[.north, .west, .east, .south, .south, .west, .south, .east, .south],
    [⟨3, 8, 3, [(7, .north)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 6, 0, [(1, .south), (4, .south)]⟩, ⟨6, 2, 2, [(4, .south)]⟩, ⟨2, 5, 1, [(4, .south)]⟩]⟩,
  -- NWNENWNEN
  ⟨[.north, .west, .north, .east, .north, .west, .north, .east, .north],
    [⟨2, 4, 2, [(3, .north)]⟩, ⟨4, 1, 3, [(3, .north)]⟩, ⟨1, 5, 1, [(3, .north)]⟩, ⟨5, 0, 4, [(3, .north)]⟩, ⟨0, 6, 0, [(3, .north)]⟩]⟩,
  -- NWNENWNES
  ⟨[.north, .west, .north, .east, .north, .west, .north, .east, .south],
    [⟨5, 7, 2, [(6, .north)]⟩, ⟨7, 4, 3, [(6, .north)]⟩, ⟨4, 8, 1, [(6, .north)]⟩, ⟨8, 0, 4, [(3, .north)]⟩, ⟨0, 2, 0, [(1, .south)]⟩]⟩,
  -- NWNENWSEN
  ⟨[.north, .west, .north, .east, .north, .west, .south, .east, .north],
    [⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 4, 2, [(6, .north)]⟩, ⟨4, 8, 0, [(6, .north)]⟩, ⟨8, 0, 4, [(3, .south)]⟩, ⟨0, 2, 3, [(1, .north)]⟩]⟩,
  -- NWNENWSES
  ⟨[.north, .west, .north, .east, .north, .west, .south, .east, .south],
    [⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 4, 2, [(6, .north)]⟩, ⟨4, 8, 0, [(6, .north)]⟩, ⟨8, 0, 4, [(3, .south)]⟩, ⟨0, 2, 3, [(1, .south)]⟩]⟩,
  -- NENENENWEN
  ⟨[.north, .east, .north, .east, .north, .east, .north, .west, .east, .north],
    [⟨4, 6, 4, [(5, .north)]⟩, ⟨6, 1, 3, [(5, .north)]⟩, ⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 7, 2, [(8, .north)]⟩]⟩,
  -- NENENENWES
  ⟨[.north, .east, .north, .east, .north, .east, .north, .west, .east, .south],
    [⟨2, 4, 4, [(3, .north)]⟩, ⟨4, 1, 2, [(3, .north)]⟩, ⟨1, 6, 1, [(3, .north)]⟩, ⟨6, 0, 0, [(3, .north)]⟩, ⟨0, 8, 5, []⟩, ⟨8, 5, 3, [(7, .south)]⟩]⟩,
  -- NENENWENEN
  ⟨[.north, .east, .north, .east, .north, .west, .east, .north, .east, .north],
    [⟨4, 8, 4, [(5, .north)]⟩, ⟨8, 6, 3, [(7, .north)]⟩, ⟨6, 9, 2, [(7, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 3, 1, [(2, .north)]⟩, ⟨3, 1, 0, [(2, .north)]⟩]⟩,
  -- NENENWENES
  ⟨[.north, .east, .north, .east, .north, .west, .east, .north, .east, .south],
    [⟨5, 9, 2, [(6, .north)]⟩, ⟨9, 7, 1, [(8, .north)]⟩, ⟨7, 10, 0, [(8, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 4, 4, [(1, .north)]⟩, ⟨4, 2, 3, [(3, .south)]⟩]⟩,
  -- NENENWENWN
  ⟨[.north, .east, .north, .east, .north, .west, .east, .north, .west, .north],
    [⟨4, 8, 4, [(5, .north)]⟩, ⟨8, 6, 3, [(7, .north)]⟩, ⟨6, 9, 1, [(7, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 3, 0, [(2, .north)]⟩, ⟨3, 1, 2, [(2, .north)]⟩]⟩,
  -- NENENWESEN
  ⟨[.north, .east, .north, .east, .north, .west, .east, .south, .east, .north],
    [⟨3, 8, 4, [(7, .north)]⟩, ⟨8, 5, 1, [(7, .north)]⟩, ⟨5, 9, 0, [(7, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 6, 3, [(1, .south)]⟩, ⟨6, 2, 2, [(4, .north)]⟩]⟩,
  -- NENENWESES
  ⟨[.north, .east, .north, .east, .north, .west, .east, .south, .east, .south],
    [⟨4, 7, 2, [(6, .north)]⟩, ⟨7, 3, 1, [(6, .north)]⟩, ⟨3, 8, 0, [(6, .north)]⟩, ⟨8, 0, 5, []⟩, ⟨0, 5, 4, [(2, .south)]⟩, ⟨5, 1, 3, [(2, .south)]⟩]⟩,
  -- NENENWESWS
  ⟨[.north, .east, .north, .east, .north, .west, .east, .south, .west, .south],
    [⟨4, 8, 2, [(5, .north)]⟩, ⟨8, 6, 1, [(7, .north)]⟩, ⟨6, 9, 0, [(7, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 3, 3, [(2, .south)]⟩, ⟨3, 1, 4, [(2, .south)]⟩]⟩,
  -- NENENWNWEN
  ⟨[.north, .east, .north, .east, .north, .west, .north, .west, .east, .north],
    [⟨4, 9, 5, [(8, .north)]⟩, ⟨9, 0, 4, [(8, .north)]⟩, ⟨0, 3, 0, [(2, .north)]⟩, ⟨3, 1, 1, [(2, .north)]⟩, ⟨1, 7, 3, []⟩, ⟨7, 5, 2, [(6, .north)]⟩]⟩,
  -- NENENWNWES
  ⟨[.north, .east, .north, .east, .north, .west, .north, .west, .east, .south],
    [⟨3, 5, 3, [(4, .north)]⟩, ⟨5, 2, 1, [(4, .north)]⟩, ⟨2, 6, 0, [(4, .north)]⟩, ⟨6, 0, 4, [(1, .north)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 7, 2, [(8, .south)]⟩]⟩,
  -- NENENWSWEN
  ⟨[.north, .east, .north, .east, .north, .west, .south, .west, .east, .north],
    [⟨2, 6, 2, [(5, .north)]⟩, ⟨6, 3, 1, [(5, .north)]⟩, ⟨3, 7, 0, [(5, .north)]⟩, ⟨7, 0, 3, [(1, .south)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 4, 4, [(8, .north)]⟩]⟩,
  -- NENENWSWES
  ⟨[.north, .east, .north, .east, .north, .west, .south, .west, .east, .south],
    [⟨2, 6, 2, [(3, .north)]⟩, ⟨6, 4, 1, [(5, .north)]⟩, ⟨4, 7, 0, [(5, .north)]⟩, ⟨7, 0, 3, [(1, .south)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 4, [(9, .south)]⟩]⟩,
  -- NENESESWEN
  ⟨[.north, .east, .north, .east, .south, .east, .south, .west, .east, .north],
    [⟨2, 6, 4, [(5, .north)]⟩, ⟨6, 1, 3, [(5, .north)]⟩, ⟨1, 4, 1, [(3, .south)]⟩, ⟨4, 0, 0, [(3, .south)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 7, 2, [(8, .north)]⟩]⟩,
  -- NENESESWES
  ⟨[.north, .east, .north, .east, .south, .east, .south, .west, .east, .south],
    [⟨1, 7, 3, [(5, .north)]⟩, ⟨7, 2, 2, [(5, .north)]⟩, ⟨2, 4, 1, [(3, .south)]⟩, ⟨4, 0, 0, [(3, .south)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 6, 4, [(8, .south)]⟩]⟩
  ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem diagrams1_checked : diagrams1.all diagramOk = true := by
  decide +kernel

private def diagrams2 : List (List Junction × List RayDiagram.Run) := [
  -- NENESWSWEN
  ⟨[.north, .east, .north, .east, .south, .west, .south, .west, .east, .north],
    [⟨4, 9, 5, [(8, .north)]⟩, ⟨9, 0, 4, [(8, .north)]⟩, ⟨0, 5, 1, [(2, .south)]⟩, ⟨5, 1, 2, [(2, .south)]⟩, ⟨1, 7, 3, []⟩, ⟨7, 3, 0, [(6, .north)]⟩]⟩,
  -- NENESWSWES
  ⟨[.north, .east, .north, .east, .south, .west, .south, .west, .east, .south],
    [⟨4, 9, 5, [(8, .north)]⟩, ⟨9, 0, 4, [(8, .north)]⟩, ⟨0, 3, 1, [(2, .south)]⟩, ⟨3, 1, 2, [(2, .south)]⟩, ⟨1, 7, 3, []⟩, ⟨7, 5, 0, [(6, .south)]⟩]⟩,
  -- NENWENENEN
  ⟨[.north, .east, .north, .west, .east, .north, .east, .north, .east, .north],
    [⟨1, 3, 4, [(2, .north)]⟩, ⟨3, 0, 3, [(2, .north)]⟩, ⟨0, 6, 5, []⟩, ⟨6, 4, 2, [(5, .north)]⟩, ⟨4, 9, 1, [(5, .north)]⟩, ⟨9, 7, 0, [(8, .north)]⟩]⟩,
  -- NENWENENES
  ⟨[.north, .east, .north, .west, .east, .north, .east, .north, .east, .south],
    [⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 7, 5, []⟩, ⟨7, 4, 4, [(5, .north)]⟩, ⟨4, 9, 3, [(5, .north)]⟩, ⟨9, 6, 1, [(8, .south)]⟩]⟩,
  -- NENWENENWN
  ⟨[.north, .east, .north, .west, .east, .north, .east, .north, .west, .north],
    [⟨3, 5, 3, [(4, .north)]⟩, ⟨5, 2, 2, [(4, .north)]⟩, ⟨2, 8, 4, []⟩, ⟨8, 6, 1, [(7, .north)]⟩, ⟨6, 9, 0, [(7, .north)]⟩, ⟨9, 0, 5, [(1, .north)]⟩]⟩,
  -- NENWENENWS
  ⟨[.north, .east, .north, .west, .east, .north, .east, .north, .west, .south],
    [⟨3, 5, 1, [(4, .north)]⟩, ⟨5, 2, 0, [(4, .north)]⟩, ⟨2, 8, 4, []⟩, ⟨8, 6, 3, [(7, .north)]⟩, ⟨6, 9, 2, [(7, .north)]⟩, ⟨9, 0, 5, [(1, .south)]⟩]⟩,
  -- NENWENESEN
  ⟨[.north, .east, .north, .west, .east, .north, .east, .south, .east, .north],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 4, 4, [(9, .north)]⟩, ⟨4, 8, 3, [(5, .south)]⟩, ⟨8, 6, 2, [(7, .north)]⟩]⟩,
  -- NENWENESES
  ⟨[.north, .east, .north, .west, .east, .north, .east, .south, .east, .south],
    [⟨1, 3, 4, [(2, .north)]⟩, ⟨3, 0, 1, [(2, .north)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 5, 3, [(8, .north)]⟩, ⟨5, 7, 2, [(6, .south)]⟩, ⟨7, 4, 0, [(6, .south)]⟩]⟩,
  -- NENWENESWS
  ⟨[.north, .east, .north, .west, .east, .north, .east, .south, .west, .south],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 4, 4, [(8, .north)]⟩, ⟨4, 7, 2, [(6, .south)]⟩, ⟨7, 5, 3, [(6, .south)]⟩]⟩,
  -- NENWENSWEN
  ⟨[.north, .east, .north, .west, .east, .north, .south, .west, .east, .north],
    [⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 1, [(2, .north)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 4, 0, [(7, .north), (5, .south)]⟩, ⟨4, 8, 4, []⟩, ⟨8, 6, 3, [(7, .north)]⟩]⟩,
  -- NENWENWNEN
  ⟨[.north, .east, .north, .west, .east, .north, .west, .north, .east, .north],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 8, 5, []⟩, ⟨8, 4, 2, [(6, .north)]⟩, ⟨4, 7, 4, [(6, .north)]⟩, ⟨7, 5, 3, [(6, .north)]⟩]⟩,
  -- NENWENWNWS
  ⟨[.north, .east, .north, .west, .east, .north, .west, .north, .west, .south],
    [⟨1, 4, 4, [(2, .north)]⟩, ⟨4, 0, 3, [(2, .north)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 6, 0, [(7, .north)]⟩, ⟨6, 8, 1, [(7, .north)]⟩, ⟨8, 3, 2, [(5, .south)]⟩]⟩,
  -- NENWESENEN
  ⟨[.north, .east, .north, .west, .east, .south, .east, .north, .east, .north],
    [⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 1, [(2, .north)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 4, 4, [(9, .south)]⟩, ⟨4, 8, 3, [(5, .north)]⟩, ⟨8, 6, 0, [(7, .north)]⟩]⟩,
  -- NENWESENES
  ⟨[.north, .east, .north, .west, .east, .south, .east, .north, .east, .south],
    [⟨1, 3, 4, [(2, .north)]⟩, ⟨3, 0, 1, [(2, .north)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 4, 3, [(9, .south)]⟩, ⟨4, 8, 2, [(5, .north)]⟩, ⟨8, 6, 0, [(7, .south)]⟩]⟩,
  -- NENWESENWN
  ⟨[.north, .east, .north, .west, .east, .south, .east, .north, .west, .north],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 4, 4, [(8, .south)]⟩, ⟨4, 7, 2, [(6, .north)]⟩, ⟨7, 5, 3, [(6, .north)]⟩]⟩,
  -- NENWESESEN
  ⟨[.north, .east, .north, .west, .east, .south, .east, .south, .east, .north],
    [⟨1, 3, 4, [(2, .north)]⟩, ⟨3, 0, 2, [(2, .north)]⟩, ⟨0, 7, 5, []⟩, ⟨7, 4, 3, [(5, .south)]⟩, ⟨4, 9, 1, [(5, .south)]⟩, ⟨9, 6, 0, [(8, .north)]⟩]⟩,
  -- NENWESESES
  ⟨[.north, .east, .north, .west, .east, .south, .east, .south, .east, .south],
    [⟨1, 3, 4, [(2, .north)]⟩, ⟨3, 0, 3, [(2, .north)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 4, 2, [(9, .south)]⟩, ⟨4, 8, 1, [(5, .south)]⟩, ⟨8, 6, 0, [(7, .south)]⟩]⟩,
  -- NENWESESWN
  ⟨[.north, .east, .north, .west, .east, .south, .east, .south, .west, .north],
    [⟨3, 6, 3, [(4, .north)]⟩, ⟨6, 2, 2, [(4, .north)]⟩, ⟨2, 8, 4, []⟩, ⟨8, 5, 1, [(7, .south)]⟩, ⟨5, 9, 0, [(7, .south)]⟩, ⟨9, 0, 5, [(1, .north)]⟩]⟩,
  -- NENWESESWS
  ⟨[.north, .east, .north, .west, .east, .south, .east, .south, .west, .south],
    [⟨1, 3, 4, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 8, 5, []⟩, ⟨8, 4, 3, [(6, .south)]⟩, ⟨4, 7, 1, [(6, .south)]⟩, ⟨7, 5, 2, [(6, .south)]⟩]⟩,
  -- NENWESNWEN
  ⟨[.north, .east, .north, .west, .east, .south, .north, .west, .east, .north],
    [⟨2, 4, 2, [(3, .north)]⟩, ⟨4, 1, 1, [(3, .north)]⟩, ⟨1, 6, 3, []⟩, ⟨6, 0, 0, [(5, .south), (3, .north)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 7, 4, [(8, .north)]⟩]⟩,
  -- NENWESNWES
  ⟨[.north, .east, .north, .west, .east, .south, .north, .west, .east, .south],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 4, 2, [(7, .south), (5, .north)]⟩, ⟨4, 8, 4, []⟩, ⟨8, 6, 3, [(7, .south)]⟩]⟩,
  -- NENWESWSES
  ⟨[.north, .east, .north, .west, .east, .south, .west, .south, .east, .south],
    [⟨1, 3, 4, [(2, .north)]⟩, ⟨3, 0, 3, [(2, .north)]⟩, ⟨0, 8, 5, []⟩, ⟨8, 4, 0, [(6, .south)]⟩, ⟨4, 7, 2, [(6, .south)]⟩, ⟨7, 5, 1, [(6, .south)]⟩]⟩,
  -- NENWESWSWN
  ⟨[.north, .east, .north, .west, .east, .south, .west, .south, .west, .north],
    [⟨1, 3, 4, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 6, 1, [(7, .south)]⟩, ⟨6, 8, 2, [(7, .south)]⟩, ⟨8, 4, 3, [(5, .north)]⟩]⟩,
  -- NENWNENWEN
  ⟨[.north, .east, .north, .west, .north, .east, .north, .west, .east, .north],
    [⟨2, 4, 2, [(3, .north)]⟩, ⟨4, 1, 1, [(3, .north)]⟩, ⟨1, 5, 3, [(3, .north)]⟩, ⟨5, 0, 0, [(3, .north)]⟩, ⟨0, 8, 5, []⟩, ⟨8, 6, 4, [(7, .north)]⟩]⟩,
  -- NENWNENWES
  ⟨[.north, .east, .north, .west, .north, .east, .north, .west, .east, .south],
    [⟨2, 4, 2, [(3, .north)]⟩, ⟨4, 1, 1, [(3, .north)]⟩, ⟨1, 6, 3, [(3, .north)]⟩, ⟨6, 0, 0, [(3, .north)]⟩, ⟨0, 8, 5, []⟩, ⟨8, 5, 4, [(7, .south)]⟩]⟩,
  -- NENWNWENEN
  ⟨[.north, .east, .north, .west, .north, .west, .east, .north, .east, .north],
    [⟨0, 9, 5, [(1, .north)]⟩, ⟨9, 6, 0, [(7, .north)]⟩, ⟨6, 8, 1, [(7, .north)]⟩, ⟨8, 2, 4, []⟩, ⟨2, 5, 3, [(4, .north)]⟩, ⟨5, 3, 2, [(4, .north)]⟩]⟩,
  -- NENWNWENES
  ⟨[.north, .east, .north, .west, .north, .west, .east, .north, .east, .south],
    [⟨0, 10, 5, [(1, .north)]⟩, ⟨10, 7, 0, [(8, .north)]⟩, ⟨7, 9, 2, [(8, .north)]⟩, ⟨9, 2, 4, []⟩, ⟨2, 6, 3, [(3, .north)]⟩, ⟨6, 4, 1, [(5, .south)]⟩]⟩,
  -- NENWNWESEN
  ⟨[.north, .east, .north, .west, .north, .west, .east, .south, .east, .north],
    [⟨0, 10, 5, [(1, .north)]⟩, ⟨10, 7, 0, [(8, .north)]⟩, ⟨7, 9, 2, [(8, .north)]⟩, ⟨9, 2, 4, []⟩, ⟨2, 6, 3, [(3, .south)]⟩, ⟨6, 4, 1, [(5, .north)]⟩]⟩,
  -- NENWNWESES
  ⟨[.north, .east, .north, .west, .north, .west, .east, .south, .east, .south],
    [⟨0, 10, 5, [(1, .north)]⟩, ⟨10, 7, 1, [(8, .north)]⟩, ⟨7, 9, 3, [(8, .north)]⟩, ⟨9, 2, 4, []⟩, ⟨2, 6, 2, [(3, .south)]⟩, ⟨6, 4, 0, [(5, .south)]⟩]⟩,
  -- NENWNWNWEN
  ⟨[.north, .east, .north, .west, .north, .west, .north, .west, .east, .north],
    [⟨1, 5, 4, [(3, .north)]⟩, ⟨5, 2, 0, [(3, .north)]⟩, ⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 0, 2, [(3, .north)]⟩, ⟨0, 8, 5, []⟩, ⟨8, 6, 3, [(7, .north)]⟩]⟩,
  -- NENWNWNWES
  ⟨[.north, .east, .north, .west, .north, .west, .north, .west, .east, .south],
    [⟨1, 4, 2, [(3, .north)]⟩, ⟨4, 0, 1, [(3, .north)]⟩, ⟨0, 6, 3, [(5, .north)]⟩, ⟨6, 2, 4, [(5, .north)]⟩, ⟨2, 9, 5, []⟩, ⟨9, 7, 0, [(8, .south)]⟩]⟩,
  -- NENWNWSWEN
  ⟨[.north, .east, .north, .west, .north, .west, .south, .west, .east, .north],
    [⟨3, 5, 1, [(4, .north)]⟩, ⟨5, 2, 0, [(4, .north)]⟩, ⟨2, 7, 3, [(6, .north)]⟩, ⟨7, 0, 4, [(1, .south)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 2, [(9, .north)]⟩]⟩,
  -- NENWNWSWES
  ⟨[.north, .east, .north, .west, .north, .west, .south, .west, .east, .south],
    [⟨3, 5, 1, [(4, .north)]⟩, ⟨5, 2, 0, [(4, .north)]⟩, ⟨2, 6, 2, [(4, .north)]⟩, ⟨6, 0, 3, [(1, .south)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 7, 4, [(8, .south)]⟩]⟩,
  -- NENWSWENEN
  ⟨[.north, .east, .north, .west, .south, .west, .east, .north, .east, .north],
    [⟨6, 8, 1, [(7, .north)]⟩, ⟨8, 5, 0, [(7, .north)]⟩, ⟨5, 10, 3, [(9, .south)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 4, 4, [(1, .north)]⟩, ⟨4, 2, 2, [(3, .north)]⟩]⟩,
  -- NENWSWENES
  ⟨[.north, .east, .north, .west, .south, .west, .east, .north, .east, .south],
    [⟨6, 8, 3, [(7, .north)]⟩, ⟨8, 5, 0, [(7, .north)]⟩, ⟨5, 10, 4, [(9, .south)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 4, 2, [(1, .north)]⟩, ⟨4, 2, 1, [(3, .south)]⟩]⟩,
  -- NENWSWESEN
  ⟨[.north, .east, .north, .west, .south, .west, .east, .south, .east, .north],
    [⟨6, 8, 1, [(7, .north)]⟩, ⟨8, 5, 0, [(7, .north)]⟩, ⟨5, 10, 2, [(9, .south)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 4, 4, [(1, .south)]⟩, ⟨4, 2, 3, [(3, .north)]⟩]⟩,
  -- NENWSWESES
  ⟨[.north, .east, .north, .west, .south, .west, .east, .south, .east, .south],
    [⟨6, 8, 1, [(7, .north)]⟩, ⟨8, 5, 0, [(7, .north)]⟩, ⟨5, 10, 4, [(9, .south)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 4, 3, [(1, .south)]⟩, ⟨4, 2, 2, [(3, .south)]⟩]⟩,
  -- NENWSWNWEN
  ⟨[.north, .east, .north, .west, .south, .west, .north, .west, .east, .north],
    [⟨3, 5, 2, [(4, .north)]⟩, ⟨5, 2, 1, [(4, .north)]⟩, ⟨2, 7, 3, [(6, .south)]⟩, ⟨7, 0, 4, [(1, .north)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 0, [(9, .north)]⟩]⟩,
  -- NENWSWNWES
  ⟨[.north, .east, .north, .west, .south, .west, .north, .west, .east, .south],
    [⟨3, 5, 1, [(4, .north)]⟩, ⟨5, 2, 0, [(4, .north)]⟩, ⟨2, 8, 3, [(6, .south)]⟩, ⟨8, 0, 4, [(1, .north)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 7, 2, [(9, .south)]⟩]⟩,
  -- NENWSWSWEN
  ⟨[.north, .east, .north, .west, .south, .west, .south, .west, .east, .north],
    [⟨3, 5, 1, [(4, .north)]⟩, ⟨5, 2, 0, [(4, .north)]⟩, ⟨2, 8, 2, [(7, .south)]⟩, ⟨8, 0, 3, [(1, .south)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 6, 4, [(9, .north)]⟩]⟩,
  -- NENWSWSWES
  ⟨[.north, .east, .north, .west, .south, .west, .south, .west, .east, .south],
    [⟨1, 4, 2, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north)]⟩, ⟨0, 6, 3, [(5, .south)]⟩, ⟨6, 2, 4, [(5, .south)]⟩, ⟨2, 9, 5, []⟩, ⟨9, 7, 1, [(8, .south)]⟩]⟩,
  -- NESENWNWEN
  ⟨[.north, .east, .south, .east, .north, .west, .north, .west, .east, .north],
    [⟨0, 10, 5, [(1, .north)]⟩, ⟨10, 2, 4, [(9, .south)]⟩, ⟨2, 5, 0, [(4, .north)]⟩, ⟨5, 3, 1, [(4, .north)]⟩, ⟨3, 8, 3, []⟩, ⟨8, 6, 2, [(7, .north)]⟩]⟩,
  -- NESENWNWES
  ⟨[.north, .east, .south, .east, .north, .west, .north, .west, .east, .south],
    [⟨0, 10, 5, [(1, .north)]⟩, ⟨10, 2, 4, [(9, .south)]⟩, ⟨2, 5, 0, [(4, .north)]⟩, ⟨5, 3, 2, [(4, .north)]⟩, ⟨3, 8, 3, []⟩, ⟨8, 6, 1, [(7, .south)]⟩]⟩,
  -- NESESWENEN
  ⟨[.north, .east, .south, .east, .south, .west, .east, .north, .east, .north],
    [⟨4, 8, 2, [(5, .north)]⟩, ⟨8, 6, 1, [(7, .south)]⟩, ⟨6, 9, 0, [(7, .south)]⟩, ⟨9, 1, 5, []⟩, ⟨1, 3, 4, [(2, .north)]⟩, ⟨3, 0, 3, [(2, .north)]⟩]⟩,
  -- NESESWENES
  ⟨[.north, .east, .south, .east, .south, .west, .east, .north, .east, .south],
    [⟨5, 9, 4, [(6, .north)]⟩, ⟨9, 7, 3, [(8, .south)]⟩, ⟨7, 10, 2, [(8, .south)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 4, 1, [(1, .north)]⟩, ⟨4, 2, 0, [(3, .south)]⟩]⟩,
  -- NESESWESEN
  ⟨[.north, .east, .south, .east, .south, .west, .east, .south, .east, .north],
    [⟨5, 9, 4, [(6, .north)]⟩, ⟨9, 7, 2, [(8, .south)]⟩, ⟨7, 10, 1, [(8, .south)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 4, 3, [(1, .south)]⟩, ⟨4, 2, 0, [(3, .north)]⟩]⟩,
  -- NESESWESES
  ⟨[.north, .east, .south, .east, .south, .west, .east, .south, .east, .south],
    [⟨3, 8, 2, [(5, .north)]⟩, ⟨8, 6, 1, [(7, .south)]⟩, ⟨6, 9, 0, [(7, .south)]⟩, ⟨9, 1, 5, []⟩, ⟨1, 4, 4, [(2, .south)]⟩, ⟨4, 0, 3, [(2, .south)]⟩]⟩,
  -- NESESWNWEN
  ⟨[.north, .east, .south, .east, .south, .west, .north, .west, .east, .north],
    [⟨0, 5, 2, [(2, .north)]⟩, ⟨5, 3, 1, [(4, .south)]⟩, ⟨3, 6, 0, [(4, .south)]⟩, ⟨6, 1, 3, [(2, .north)]⟩, ⟨1, 9, 5, []⟩, ⟨9, 7, 4, [(8, .north)]⟩]⟩,
  -- NESESWNWES
  ⟨[.north, .east, .south, .east, .south, .west, .north, .west, .east, .south],
    [⟨3, 7, 2, [(4, .north)]⟩, ⟨7, 5, 1, [(6, .south)]⟩, ⟨5, 8, 0, [(6, .south)]⟩, ⟨8, 0, 3, [(1, .north)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 2, 4, [(9, .south)]⟩]⟩,
  -- NESESWSWEN
  ⟨[.north, .east, .south, .east, .south, .west, .south, .west, .east, .north],
    [⟨2, 7, 3, [(3, .north)]⟩, ⟨7, 4, 2, [(5, .south)]⟩, ⟨4, 8, 1, [(5, .south)]⟩, ⟨8, 0, 4, [(1, .south)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 6, 0, [(9, .north)]⟩]⟩,
  -- NESESWSWES
  ⟨[.north, .east, .south, .east, .south, .west, .south, .west, .east, .south],
    [⟨0, 10, 5, [(1, .north)]⟩, ⟨10, 2, 4, [(9, .south)]⟩, ⟨2, 5, 0, [(4, .south)]⟩, ⟨5, 3, 1, [(4, .south)]⟩, ⟨3, 8, 3, []⟩, ⟨8, 6, 2, [(7, .south)]⟩]⟩,
  -- NESWSWENEN
  ⟨[.north, .east, .south, .west, .south, .west, .east, .north, .east, .north],
    [⟨0, 9, 5, [(1, .north)]⟩, ⟨9, 6, 2, [(7, .south)]⟩, ⟨6, 8, 3, [(7, .south)]⟩, ⟨8, 3, 4, []⟩, ⟨3, 5, 1, [(4, .north)]⟩, ⟨5, 2, 0, [(4, .north)]⟩]⟩,
  -- NESWSWENES
  ⟨[.north, .east, .south, .west, .south, .west, .east, .north, .east, .south],
    [⟨0, 10, 5, [(1, .north)]⟩, ⟨10, 5, 2, [(8, .south)]⟩, ⟨5, 9, 3, [(8, .south)]⟩, ⟨9, 2, 4, []⟩, ⟨2, 7, 1, [(3, .north)]⟩, ⟨7, 4, 0, [(6, .south)]⟩]⟩,
  -- NESWSWESEN
  ⟨[.north, .east, .south, .west, .south, .west, .east, .south, .east, .north],
    [⟨0, 10, 5, [(1, .north)]⟩, ⟨10, 7, 0, [(8, .south)]⟩, ⟨7, 9, 3, [(8, .south)]⟩, ⟨9, 2, 4, []⟩, ⟨2, 6, 2, [(3, .south)]⟩, ⟨6, 4, 1, [(5, .north)]⟩]⟩,
  -- NESWSWESES
  ⟨[.north, .east, .south, .west, .south, .west, .east, .south, .east, .south],
    [⟨0, 10, 5, [(1, .north)]⟩, ⟨10, 7, 0, [(8, .south)]⟩, ⟨7, 9, 1, [(8, .south)]⟩, ⟨9, 2, 4, []⟩, ⟨2, 6, 3, [(3, .south)]⟩, ⟨6, 4, 2, [(5, .south)]⟩]⟩,
  -- NESWSWNWEN
  ⟨[.north, .east, .south, .west, .south, .west, .north, .west, .east, .north],
    [⟨1, 6, 4, [(2, .north)]⟩, ⟨6, 3, 1, [(4, .south)]⟩, ⟨3, 5, 2, [(4, .south)]⟩, ⟨5, 0, 3, [(2, .north)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 7, 0, [(8, .north)]⟩]⟩,
  -- NESWSWNWES
  ⟨[.north, .east, .south, .west, .south, .west, .north, .west, .east, .south],
    [⟨1, 6, 4, [(2, .north)]⟩, ⟨6, 3, 0, [(4, .south)]⟩, ⟨3, 5, 1, [(4, .south)]⟩, ⟨5, 0, 2, [(2, .north)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 7, 3, [(8, .south)]⟩]⟩,
  -- NNWENENWEN
  ⟨[.north, .north, .west, .east, .north, .east, .north, .west, .east, .north],
    [⟨4, 7, 0, [(5, .north), (6, .north)]⟩, ⟨7, 1, 4, []⟩, ⟨1, 3, 3, [(2, .north)]⟩, ⟨3, 0, 1, [(2, .north)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 2, [(9, .north)]⟩]⟩,
  -- NNWENENWES
  ⟨[.north, .north, .west, .east, .north, .east, .north, .west, .east, .south],
    [⟨4, 7, 3, [(5, .north), (6, .north)]⟩, ⟨7, 1, 4, []⟩, ⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 1, [(2, .north)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 0, [(9, .south)]⟩]⟩,
  -- NNWENWNWEN
  ⟨[.north, .north, .west, .east, .north, .west, .north, .west, .east, .north],
    [⟨7, 10, 1, [(8, .north), (9, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 3, 0, [(2, .north)]⟩, ⟨3, 1, 2, [(2, .north)]⟩, ⟨1, 6, 4, []⟩, ⟨6, 4, 3, [(5, .north)]⟩]⟩,
  -- NNWENWNWES
  ⟨[.north, .north, .west, .east, .north, .west, .north, .west, .east, .south],
    [⟨7, 10, 1, [(8, .north), (9, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 4, 2, [(2, .north)]⟩, ⟨4, 1, 3, [(2, .north)]⟩, ⟨1, 6, 4, []⟩, ⟨6, 3, 0, [(5, .south)]⟩]⟩,
  -- NNWESESWEN
  ⟨[.north, .north, .west, .east, .south, .east, .south, .west, .east, .north],
    [⟨3, 7, 0, [(4, .north), (6, .north)]⟩, ⟨7, 1, 3, []⟩, ⟨1, 5, 2, [(2, .south)]⟩, ⟨5, 0, 1, [(2, .south)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 4, [(9, .north)]⟩]⟩,
  -- NNWESESWES
  ⟨[.north, .north, .west, .east, .south, .east, .south, .west, .east, .south],
    [⟨4, 7, 1, [(5, .north), (6, .north)]⟩, ⟨7, 1, 3, []⟩, ⟨1, 3, 2, [(2, .south)]⟩, ⟨3, 0, 0, [(2, .south)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 4, [(9, .south)]⟩]⟩,
  -- NNWESWSWEN
  ⟨[.north, .north, .west, .east, .south, .west, .south, .west, .east, .north],
    [⟨5, 9, 1, [(6, .north), (7, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 3, 0, [(2, .south)]⟩, ⟨3, 1, 3, [(2, .south)]⟩, ⟨1, 8, 4, []⟩, ⟨8, 4, 2, [(7, .north)]⟩]⟩,
  -- NNWESWSWES
  ⟨[.north, .north, .west, .east, .south, .west, .south, .west, .east, .south],
    [⟨7, 10, 0, [(8, .north), (9, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 3, 1, [(2, .south)]⟩, ⟨3, 1, 2, [(2, .south)]⟩, ⟨1, 6, 4, []⟩, ⟨6, 4, 3, [(5, .south)]⟩]⟩,
  -- NSWENENWEN
  ⟨[.north, .south, .west, .east, .north, .east, .north, .west, .east, .north],
    [⟨4, 7, 2, [(5, .north), (6, .south)]⟩, ⟨7, 1, 4, []⟩, ⟨1, 3, 3, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 1, [(9, .north)]⟩]⟩,
  -- NSWENENWES
  ⟨[.north, .south, .west, .east, .north, .east, .north, .west, .east, .south],
    [⟨4, 7, 2, [(5, .north), (6, .south)]⟩, ⟨7, 1, 4, []⟩, ⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 3, [(9, .south)]⟩]⟩,
  -- NSWENWNWEN
  ⟨[.north, .south, .west, .east, .north, .west, .north, .west, .east, .north],
    [⟨7, 10, 0, [(8, .north), (9, .south)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 3, 1, [(2, .north)]⟩, ⟨3, 1, 2, [(2, .north)]⟩, ⟨1, 6, 4, []⟩, ⟨6, 4, 3, [(5, .north)]⟩]⟩,
  -- NSWENWNWES
  ⟨[.north, .south, .west, .east, .north, .west, .north, .west, .east, .south],
    [⟨7, 10, 1, [(8, .north), (9, .south)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 3, 2, [(2, .north)]⟩, ⟨3, 1, 3, [(2, .north)]⟩, ⟨1, 6, 4, []⟩, ⟨6, 4, 0, [(5, .south)]⟩]⟩,
  -- NSWESESWEN
  ⟨[.north, .south, .west, .east, .south, .east, .south, .west, .east, .north],
    [⟨4, 7, 2, [(5, .north), (6, .south)]⟩, ⟨7, 1, 4, []⟩, ⟨1, 3, 1, [(2, .south)]⟩, ⟨3, 0, 0, [(2, .south)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 3, [(9, .north)]⟩]⟩,
  -- NSWESESWES
  ⟨[.north, .south, .west, .east, .south, .east, .south, .west, .east, .south],
    [⟨2, 7, 3, [(5, .north), (6, .south)]⟩, ⟨7, 1, 4, []⟩, ⟨1, 4, 1, [(3, .south)]⟩, ⟨4, 0, 0, [(3, .south)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 2, [(9, .south)]⟩]⟩,
  -- NSWESWSWEN
  ⟨[.north, .south, .west, .east, .south, .west, .south, .west, .east, .north],
    [⟨7, 10, 1, [(8, .north), (9, .south)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 3, 0, [(2, .south)]⟩, ⟨3, 1, 3, [(2, .south)]⟩, ⟨1, 6, 4, []⟩, ⟨6, 4, 2, [(5, .north)]⟩]⟩
  ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem diagrams2_checked : diagrams2.all diagramOk = true := by
  decide +kernel

private def diagrams3 : List (List Junction × List RayDiagram.Run) := [
  -- NSWESWSWES
  ⟨[.north, .south, .west, .east, .south, .west, .south, .west, .east, .south],
    [⟨7, 10, 1, [(8, .north), (9, .south)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 3, 0, [(2, .south)]⟩, ⟨3, 1, 3, [(2, .south)]⟩, ⟨1, 6, 4, []⟩, ⟨6, 4, 2, [(5, .south)]⟩]⟩,
  -- NWENENNWEN
  ⟨[.north, .west, .east, .north, .east, .north, .north, .west, .east, .north],
    [⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 2, 4, []⟩, ⟨2, 4, 3, [(3, .north)]⟩, ⟨4, 0, 2, [(3, .north), (1, .north)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 0, [(9, .north)]⟩]⟩,
  -- NWENENNWES
  ⟨[.north, .west, .east, .north, .east, .north, .north, .west, .east, .south],
    [⟨5, 7, 2, [(6, .north)]⟩, ⟨7, 2, 3, []⟩, ⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north), (1, .north)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 4, [(9, .south)]⟩]⟩,
  -- NWENENSWEN
  ⟨[.north, .west, .east, .north, .east, .north, .south, .west, .east, .north],
    [⟨5, 7, 2, [(6, .north)]⟩, ⟨7, 2, 4, []⟩, ⟨2, 4, 3, [(3, .north)]⟩, ⟨4, 0, 1, [(3, .north), (1, .south)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 0, [(9, .north)]⟩]⟩,
  -- NWENENSWES
  ⟨[.north, .west, .east, .north, .east, .north, .south, .west, .east, .south],
    [⟨5, 7, 2, [(6, .north)]⟩, ⟨7, 2, 4, []⟩, ⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north), (1, .south)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 3, [(9, .south)]⟩]⟩,
  -- NWENENWNEN
  ⟨[.north, .west, .east, .north, .east, .north, .west, .north, .east, .north],
    [⟨5, 7, 0, [(6, .north)]⟩, ⟨7, 1, 3, []⟩, ⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 1, [(2, .north)]⟩, ⟨0, 9, 5, [(8, .north)]⟩, ⟨9, 4, 4, [(8, .north)]⟩]⟩,
  -- NWENENWNES
  ⟨[.north, .west, .east, .north, .east, .north, .west, .north, .east, .south],
    [⟨4, 6, 2, [(5, .north)]⟩, ⟨6, 1, 4, []⟩, ⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 10, 5, [(7, .north)]⟩, ⟨10, 8, 3, [(9, .south)]⟩]⟩,
  -- NWENENWSEN
  ⟨[.north, .west, .east, .north, .east, .north, .west, .south, .east, .north],
    [⟨4, 6, 2, [(5, .north)]⟩, ⟨6, 1, 3, []⟩, ⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 10, 5, [(7, .south)]⟩, ⟨10, 8, 4, [(9, .north)]⟩]⟩,
  -- NWENENWSES
  ⟨[.north, .west, .east, .north, .east, .north, .west, .south, .east, .south],
    [⟨5, 7, 2, [(6, .north)]⟩, ⟨7, 2, 3, []⟩, ⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north)]⟩, ⟨0, 9, 5, [(8, .south)]⟩, ⟨9, 1, 4, [(8, .south)]⟩]⟩,
  -- NWENESNWES
  ⟨[.north, .west, .east, .north, .east, .south, .north, .west, .east, .south],
    [⟨8, 10, 1, [(9, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 7, 4, [(1, .north)]⟩, ⟨7, 2, 0, [(5, .south), (3, .north)]⟩, ⟨2, 6, 3, []⟩, ⟨6, 4, 2, [(5, .south)]⟩]⟩,
  -- NWENESWSES
  ⟨[.north, .west, .east, .north, .east, .south, .west, .south, .east, .south],
    [⟨7, 9, 0, [(8, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 6, 4, [(1, .north)]⟩, ⟨6, 2, 1, [(4, .south)]⟩, ⟨2, 5, 3, [(4, .south)]⟩, ⟨5, 3, 2, [(4, .south)]⟩]⟩,
  -- NWENNWNWES
  ⟨[.north, .west, .east, .north, .north, .west, .north, .west, .east, .south],
    [⟨8, 10, 0, [(9, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 4, 2, [(1, .north), (3, .north)]⟩, ⟨4, 2, 3, [(3, .north)]⟩, ⟨2, 7, 4, []⟩, ⟨7, 5, 1, [(6, .south)]⟩]⟩,
  -- NWENSWENEN
  ⟨[.north, .west, .east, .north, .south, .west, .east, .north, .east, .north],
    [⟨7, 9, 1, [(8, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 6, 0, [(3, .north), (5, .south)]⟩, ⟨6, 2, 4, []⟩, ⟨2, 4, 3, [(3, .north)]⟩, ⟨4, 1, 2, [(3, .north)]⟩]⟩,
  -- NWENSWSWEN
  ⟨[.north, .west, .east, .north, .south, .west, .south, .west, .east, .north],
    [⟨8, 10, 0, [(9, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 4, 2, [(1, .north), (3, .south)]⟩, ⟨4, 2, 3, [(3, .south)]⟩, ⟨2, 7, 4, []⟩, ⟨7, 5, 1, [(6, .north)]⟩]⟩,
  -- NWENWNENEN
  ⟨[.north, .west, .east, .north, .west, .north, .east, .north, .east, .north],
    [⟨6, 8, 0, [(7, .north)]⟩, ⟨8, 0, 5, []⟩, ⟨0, 5, 1, [(3, .north)]⟩, ⟨5, 2, 4, [(3, .north)]⟩, ⟨2, 4, 3, [(3, .north)]⟩, ⟨4, 1, 2, [(3, .north)]⟩]⟩,
  -- NWENWNWNEN
  ⟨[.north, .west, .east, .north, .west, .north, .west, .north, .east, .north],
    [⟨6, 8, 0, [(7, .north)]⟩, ⟨8, 0, 5, []⟩, ⟨0, 5, 1, [(3, .north)]⟩, ⟨5, 1, 2, [(3, .north)]⟩, ⟨1, 4, 4, [(3, .north)]⟩, ⟨4, 2, 3, [(3, .north)]⟩]⟩,
  -- NWENWNWNES
  ⟨[.north, .west, .east, .north, .west, .north, .west, .north, .east, .south],
    [⟨7, 9, 2, [(8, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 3, 1, [(2, .north)]⟩, ⟨3, 1, 3, [(2, .north)]⟩, ⟨1, 6, 4, [(2, .north)]⟩, ⟨6, 4, 0, [(5, .south)]⟩]⟩,
  -- NWENWNWSEN
  ⟨[.north, .west, .east, .north, .west, .north, .west, .south, .east, .north],
    [⟨7, 10, 0, [(9, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 3, 1, [(2, .north)]⟩, ⟨3, 1, 2, [(2, .north)]⟩, ⟨1, 8, 4, [(4, .south)]⟩, ⟨8, 5, 3, [(6, .north)]⟩]⟩,
  -- NWENWNWSES
  ⟨[.north, .west, .east, .north, .west, .north, .west, .south, .east, .south],
    [⟨7, 9, 4, [(8, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 3, 0, [(2, .north)]⟩, ⟨3, 1, 2, [(2, .north)]⟩, ⟨1, 6, 3, [(5, .south)]⟩, ⟨6, 4, 1, [(5, .south)]⟩]⟩,
  -- NWESENSWEN
  ⟨[.north, .west, .east, .south, .east, .north, .south, .west, .east, .north],
    [⟨8, 10, 1, [(9, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 7, 4, [(1, .south)]⟩, ⟨7, 2, 0, [(5, .north), (3, .south)]⟩, ⟨2, 6, 3, []⟩, ⟨6, 4, 2, [(5, .north)]⟩]⟩,
  -- NWESENWNEN
  ⟨[.north, .west, .east, .south, .east, .north, .west, .north, .east, .north],
    [⟨7, 9, 1, [(8, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 6, 4, [(1, .south)]⟩, ⟨6, 2, 0, [(4, .north)]⟩, ⟨2, 5, 3, [(4, .north)]⟩, ⟨5, 3, 2, [(4, .north)]⟩]⟩,
  -- NWESESNWES
  ⟨[.north, .west, .east, .south, .east, .south, .north, .west, .east, .south],
    [⟨4, 7, 2, [(6, .north)]⟩, ⟨7, 2, 4, []⟩, ⟨2, 5, 1, [(3, .south)]⟩, ⟨5, 0, 0, [(3, .south), (1, .north)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 3, [(9, .south)]⟩]⟩,
  -- NWESESSWEN
  ⟨[.north, .west, .east, .south, .east, .south, .south, .west, .east, .north],
    [⟨5, 7, 2, [(6, .north)]⟩, ⟨7, 2, 3, []⟩, ⟨2, 4, 1, [(3, .south)]⟩, ⟨4, 0, 0, [(3, .south), (1, .south)]⟩, ⟨0, 10, 5, []⟩, ⟨10, 8, 4, [(9, .north)]⟩]⟩,
  -- NWESESWNEN
  ⟨[.north, .west, .east, .south, .east, .south, .west, .north, .east, .north],
    [⟨3, 6, 0, [(5, .north)]⟩, ⟨6, 1, 3, []⟩, ⟨1, 4, 2, [(2, .south)]⟩, ⟨4, 0, 1, [(2, .south)]⟩, ⟨0, 10, 5, [(7, .north)]⟩, ⟨10, 8, 4, [(9, .north)]⟩]⟩,
  -- NWESESWNES
  ⟨[.north, .west, .east, .south, .east, .south, .west, .north, .east, .south],
    [⟨4, 6, 2, [(5, .north)]⟩, ⟨6, 1, 4, []⟩, ⟨1, 3, 3, [(2, .south)]⟩, ⟨3, 0, 0, [(2, .south)]⟩, ⟨0, 10, 5, [(7, .north)]⟩, ⟨10, 8, 1, [(9, .south)]⟩]⟩,
  -- NWESESWSEN
  ⟨[.north, .west, .east, .south, .east, .south, .west, .south, .east, .north],
    [⟨3, 6, 2, [(5, .north)]⟩, ⟨6, 1, 3, []⟩, ⟨1, 4, 1, [(2, .south)]⟩, ⟨4, 0, 0, [(2, .south)]⟩, ⟨0, 10, 5, [(7, .south)]⟩, ⟨10, 8, 4, [(9, .north)]⟩]⟩,
  -- NWESESWSES
  ⟨[.north, .west, .east, .south, .east, .south, .west, .south, .east, .south],
    [⟨6, 8, 1, [(7, .north)]⟩, ⟨8, 2, 5, []⟩, ⟨2, 5, 4, [(3, .south)]⟩, ⟨5, 0, 0, [(3, .south)]⟩, ⟨0, 4, 3, [(3, .south)]⟩, ⟨4, 1, 2, [(3, .south)]⟩]⟩,
  -- NWESNWENEN
  ⟨[.north, .west, .east, .south, .north, .west, .east, .north, .east, .north],
    [⟨7, 9, 2, [(8, .north)]⟩, ⟨9, 5, 3, []⟩, ⟨5, 10, 0, [(6, .south), (8, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 4, 4, [(1, .north)]⟩, ⟨4, 2, 1, [(3, .north)]⟩]⟩,
  -- NWESNWENES
  ⟨[.north, .west, .east, .south, .north, .west, .east, .north, .east, .south],
    [⟨7, 9, 3, [(8, .north)]⟩, ⟨9, 5, 4, []⟩, ⟨5, 10, 0, [(6, .south), (8, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 4, 2, [(1, .north)]⟩, ⟨4, 2, 1, [(3, .south)]⟩]⟩,
  -- NWESNWESEN
  ⟨[.north, .west, .east, .south, .north, .west, .east, .south, .east, .north],
    [⟨7, 9, 1, [(8, .north)]⟩, ⟨9, 5, 2, []⟩, ⟨5, 10, 0, [(6, .south), (8, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 4, 4, [(1, .south)]⟩, ⟨4, 2, 3, [(3, .north)]⟩]⟩,
  -- NWESNWESES
  ⟨[.north, .west, .east, .south, .north, .west, .east, .south, .east, .south],
    [⟨7, 9, 1, [(8, .north)]⟩, ⟨9, 5, 2, []⟩, ⟨5, 10, 0, [(6, .south), (8, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 4, 4, [(1, .south)]⟩, ⟨4, 2, 3, [(3, .south)]⟩]⟩,
  -- NWESWSESES
  ⟨[.north, .west, .east, .south, .west, .south, .east, .south, .east, .south],
    [⟨6, 8, 1, [(7, .north)]⟩, ⟨8, 0, 5, []⟩, ⟨0, 5, 0, [(3, .south)]⟩, ⟨5, 1, 4, [(3, .south)]⟩, ⟨1, 4, 3, [(3, .south)]⟩, ⟨4, 2, 2, [(3, .south)]⟩]⟩,
  -- NWESWSWNEN
  ⟨[.north, .west, .east, .south, .west, .south, .west, .north, .east, .north],
    [⟨8, 10, 4, [(9, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 3, 1, [(2, .south)]⟩, ⟨3, 1, 2, [(2, .south)]⟩, ⟨1, 7, 3, [(4, .north)]⟩, ⟨7, 5, 0, [(6, .north)]⟩]⟩,
  -- NWESWSWNES
  ⟨[.north, .west, .east, .south, .west, .south, .west, .north, .east, .south],
    [⟨8, 10, 0, [(9, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 3, 1, [(2, .south)]⟩, ⟨3, 1, 2, [(2, .south)]⟩, ⟨1, 7, 4, [(4, .north)]⟩, ⟨7, 5, 3, [(6, .south)]⟩]⟩,
  -- NWESWSWSEN
  ⟨[.north, .west, .east, .south, .west, .south, .west, .south, .east, .north],
    [⟨7, 10, 4, [(9, .north)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 3, 0, [(2, .south)]⟩, ⟨3, 1, 1, [(2, .south)]⟩, ⟨1, 8, 3, [(4, .south)]⟩, ⟨8, 5, 2, [(6, .north)]⟩]⟩,
  -- NWESWSWSES
  ⟨[.north, .west, .east, .south, .west, .south, .west, .south, .east, .south],
    [⟨5, 8, 0, [(7, .north)]⟩, ⟨8, 0, 5, []⟩, ⟨0, 6, 1, [(3, .south)]⟩, ⟨6, 1, 2, [(3, .south)]⟩, ⟨1, 4, 4, [(3, .south)]⟩, ⟨4, 2, 3, [(3, .south)]⟩]⟩,
  -- NWNENWENEN
  ⟨[.north, .west, .north, .east, .north, .west, .east, .north, .east, .north],
    [⟨6, 8, 3, [(7, .north)]⟩, ⟨8, 5, 4, [(7, .north)]⟩, ⟨5, 9, 0, [(7, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 4, 2, [(1, .north)]⟩, ⟨4, 2, 1, [(3, .north)]⟩]⟩,
  -- NWNENWENES
  ⟨[.north, .west, .north, .east, .north, .west, .east, .north, .east, .south],
    [⟨6, 8, 3, [(7, .north)]⟩, ⟨8, 5, 4, [(7, .north)]⟩, ⟨5, 9, 2, [(7, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 4, 1, [(1, .north)]⟩, ⟨4, 2, 0, [(3, .south)]⟩]⟩,
  -- NWNENWESEN
  ⟨[.north, .west, .north, .east, .north, .west, .east, .south, .east, .north],
    [⟨5, 8, 1, [(7, .north)]⟩, ⟨8, 4, 2, [(7, .north)]⟩, ⟨4, 9, 0, [(7, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 6, 4, [(1, .south)]⟩, ⟨6, 2, 3, [(3, .north)]⟩]⟩,
  -- NWNENWESES
  ⟨[.north, .west, .north, .east, .north, .west, .east, .south, .east, .south],
    [⟨6, 8, 3, [(7, .north)]⟩, ⟨8, 5, 4, [(7, .north)]⟩, ⟨5, 9, 2, [(7, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 4, 1, [(1, .south)]⟩, ⟨4, 2, 0, [(3, .south)]⟩]⟩,
  -- NENWENENWEN
  ⟨[.north, .east, .north, .west, .east, .north, .east, .north, .west, .east, .north],
    [⟨4, 6, 3, [(5, .north)]⟩, ⟨6, 3, 2, [(5, .north)]⟩, ⟨3, 9, 5, []⟩, ⟨9, 7, 1, [(8, .north)]⟩, ⟨7, 10, 0, [(8, .north)]⟩, ⟨10, 0, 6, []⟩, ⟨0, 2, 4, [(1, .north)]⟩]⟩,
  -- NENWENENWES
  ⟨[.north, .east, .north, .west, .east, .north, .east, .north, .west, .east, .south],
    [⟨4, 6, 3, [(5, .north)]⟩, ⟨6, 3, 2, [(5, .north)]⟩, ⟨3, 9, 4, []⟩, ⟨9, 7, 1, [(8, .north)]⟩, ⟨7, 10, 0, [(8, .north)]⟩, ⟨10, 0, 6, []⟩, ⟨0, 2, 5, [(1, .south)]⟩]⟩,
  -- NENWENWNWEN
  ⟨[.north, .east, .north, .west, .east, .north, .west, .north, .west, .east, .north],
    [⟨1, 3, 4, [(2, .north)]⟩, ⟨3, 0, 3, [(2, .north)]⟩, ⟨0, 10, 6, []⟩, ⟨10, 7, 1, [(8, .north)]⟩, ⟨7, 9, 2, [(8, .north)]⟩, ⟨9, 4, 5, []⟩, ⟨4, 6, 0, [(5, .north)]⟩]⟩,
  -- NENWENWNWES
  ⟨[.north, .east, .north, .west, .east, .north, .west, .north, .west, .east, .south],
    [⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 10, 6, []⟩, ⟨10, 7, 1, [(8, .north)]⟩, ⟨7, 9, 4, [(8, .north)]⟩, ⟨9, 4, 5, []⟩, ⟨4, 6, 3, [(5, .south)]⟩]⟩,
  -- NENWESESWEN
  ⟨[.north, .east, .north, .west, .east, .south, .east, .south, .west, .east, .north],
    [⟨2, 4, 4, [(3, .north)]⟩, ⟨4, 1, 3, [(3, .north)]⟩, ⟨1, 8, 5, []⟩, ⟨8, 5, 1, [(7, .south)]⟩, ⟨5, 9, 0, [(7, .south)]⟩, ⟨9, 0, 6, []⟩, ⟨0, 6, 2, [(3, .north)]⟩]⟩,
  -- NENWESESWES
  ⟨[.north, .east, .north, .west, .east, .south, .east, .south, .west, .east, .south],
    [⟨4, 6, 1, [(5, .north)]⟩, ⟨6, 3, 0, [(5, .north)]⟩, ⟨3, 9, 5, []⟩, ⟨9, 7, 4, [(8, .south)]⟩, ⟨7, 10, 2, [(8, .south)]⟩, ⟨10, 0, 6, []⟩, ⟨0, 2, 3, [(1, .south)]⟩]⟩,
  -- NENWESWSWEN
  ⟨[.north, .east, .north, .west, .east, .south, .west, .south, .west, .east, .north],
    [⟨1, 4, 2, [(3, .north)]⟩, ⟨4, 0, 1, [(3, .north)]⟩, ⟨0, 10, 6, []⟩, ⟨10, 6, 0, [(8, .south)]⟩, ⟨6, 9, 3, [(8, .south)]⟩, ⟨9, 2, 5, []⟩, ⟨2, 7, 4, [(5, .north)]⟩]⟩,
  -- NENWESWSWES
  ⟨[.north, .east, .north, .west, .east, .south, .west, .south, .west, .east, .south],
    [⟨2, 4, 3, [(3, .north)]⟩, ⟨4, 0, 2, [(3, .north)]⟩, ⟨0, 10, 6, []⟩, ⟨10, 7, 0, [(8, .south)]⟩, ⟨7, 9, 1, [(8, .south)]⟩, ⟨9, 1, 5, []⟩, ⟨1, 6, 4, [(5, .south)]⟩]⟩,
  -- NWENENWENEN
  ⟨[.north, .west, .east, .north, .east, .north, .west, .east, .north, .east, .north],
    [⟨4, 6, 0, [(5, .north)]⟩, ⟨6, 1, 5, []⟩, ⟨1, 3, 4, [(2, .north)]⟩, ⟨3, 0, 2, [(2, .north)]⟩, ⟨0, 10, 6, []⟩, ⟨10, 7, 3, [(8, .north)]⟩, ⟨7, 9, 1, [(8, .north)]⟩]⟩,
  -- NWENENWENES
  ⟨[.north, .west, .east, .north, .east, .north, .west, .east, .north, .east, .south],
    [⟨4, 6, 1, [(5, .north)]⟩, ⟨6, 1, 5, []⟩, ⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 11, 6, []⟩, ⟨11, 7, 4, [(10, .north)]⟩, ⟨7, 9, 3, [(8, .south)]⟩]⟩,
  -- NWENENWESEN
  ⟨[.north, .west, .east, .north, .east, .north, .west, .east, .south, .east, .north],
    [⟨4, 6, 4, [(5, .north)]⟩, ⟨6, 1, 5, []⟩, ⟨1, 3, 3, [(2, .north)]⟩, ⟨3, 0, 2, [(2, .north)]⟩, ⟨0, 11, 6, []⟩, ⟨11, 7, 1, [(10, .south)]⟩, ⟨7, 9, 0, [(8, .north)]⟩]⟩,
  -- NWENENWESES
  ⟨[.north, .west, .east, .north, .east, .north, .west, .east, .south, .east, .south],
    [⟨4, 8, 4, [(5, .north)]⟩, ⟨8, 1, 5, []⟩, ⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 9, 6, []⟩, ⟨9, 6, 3, [(7, .south)]⟩, ⟨6, 10, 2, [(7, .south)]⟩]⟩,
  -- NWENENWNWEN
  ⟨[.north, .west, .east, .north, .east, .north, .west, .north, .west, .east, .north],
    [⟨9, 11, 3, [(10, .north)]⟩, ⟨11, 0, 6, []⟩, ⟨0, 8, 5, [(1, .north)]⟩, ⟨8, 5, 1, [(6, .north)]⟩, ⟨5, 7, 2, [(6, .north)]⟩, ⟨7, 2, 4, []⟩, ⟨2, 4, 0, [(3, .north)]⟩]⟩,
  -- NWENENWNWES
  ⟨[.north, .west, .east, .north, .east, .north, .west, .north, .west, .east, .south],
    [⟨7, 9, 3, [(8, .north)]⟩, ⟨9, 3, 4, []⟩, ⟨3, 6, 2, [(5, .north)]⟩, ⟨6, 2, 1, [(5, .north)]⟩, ⟨2, 11, 5, [(10, .north)]⟩, ⟨11, 0, 6, []⟩, ⟨0, 4, 0, [(1, .south)]⟩]⟩,
  -- NWENENWSWEN
  ⟨[.north, .west, .east, .north, .east, .north, .west, .south, .west, .east, .north],
    [⟨7, 9, 0, [(8, .north)]⟩, ⟨9, 3, 3, []⟩, ⟨3, 5, 2, [(4, .north)]⟩, ⟨5, 2, 1, [(4, .north)]⟩, ⟨2, 11, 4, [(10, .south)]⟩, ⟨11, 0, 6, []⟩, ⟨0, 6, 5, [(1, .north)]⟩]⟩,
  -- NWENENWSWES
  ⟨[.north, .west, .east, .north, .east, .north, .west, .south, .west, .east, .south],
    [⟨7, 9, 0, [(8, .north)]⟩, ⟨9, 4, 4, []⟩, ⟨4, 6, 3, [(5, .north)]⟩, ⟨6, 3, 2, [(5, .north)]⟩, ⟨3, 11, 5, [(10, .south)]⟩, ⟨11, 0, 6, []⟩, ⟨0, 2, 1, [(1, .south)]⟩]⟩,
  -- NWENESWSWEN
  ⟨[.north, .west, .east, .north, .east, .south, .west, .south, .west, .east, .north],
    [⟨9, 11, 0, [(10, .north)]⟩, ⟨11, 0, 6, []⟩, ⟨0, 8, 5, [(1, .north)]⟩, ⟨8, 4, 2, [(6, .south)]⟩, ⟨4, 7, 3, [(6, .south)]⟩, ⟨7, 2, 4, []⟩, ⟨2, 5, 1, [(3, .north)]⟩]⟩,
  -- NWENWNWENEN
  ⟨[.north, .west, .east, .north, .west, .north, .west, .east, .north, .east, .north],
    [⟨8, 10, 4, [(9, .north)]⟩, ⟨10, 0, 6, []⟩, ⟨0, 3, 0, [(2, .north)]⟩, ⟨3, 1, 1, [(2, .north)]⟩, ⟨1, 7, 5, []⟩, ⟨7, 4, 3, [(5, .north)]⟩, ⟨4, 6, 2, [(5, .north)]⟩]⟩,
  -- NWENWNWENES
  ⟨[.north, .west, .east, .north, .west, .north, .west, .east, .north, .east, .south],
    [⟨9, 11, 1, [(10, .north)]⟩, ⟨11, 0, 6, []⟩, ⟨0, 3, 0, [(2, .north)]⟩, ⟨3, 1, 2, [(2, .north)]⟩, ⟨1, 8, 5, []⟩, ⟨8, 4, 4, [(7, .north)]⟩, ⟨4, 6, 3, [(5, .south)]⟩]⟩,
  -- NWENWNWESEN
  ⟨[.north, .west, .east, .north, .west, .north, .west, .east, .south, .east, .north],
    [⟨9, 11, 0, [(10, .north)]⟩, ⟨11, 0, 6, []⟩, ⟨0, 3, 3, [(2, .north)]⟩, ⟨3, 1, 4, [(2, .north)]⟩, ⟨1, 8, 5, []⟩, ⟨8, 4, 2, [(7, .south)]⟩, ⟨4, 6, 1, [(5, .north)]⟩]⟩,
  -- NWENWNWESES
  ⟨[.north, .west, .east, .north, .west, .north, .west, .east, .south, .east, .south],
    [⟨9, 11, 1, [(10, .north)]⟩, ⟨11, 0, 6, []⟩, ⟨0, 5, 3, [(2, .north)]⟩, ⟨5, 1, 4, [(2, .north)]⟩, ⟨1, 8, 5, []⟩, ⟨8, 3, 2, [(7, .south)]⟩, ⟨3, 6, 0, [(4, .south)]⟩]⟩,
  -- NWESENWNWES
  ⟨[.north, .west, .east, .south, .east, .north, .west, .north, .west, .east, .south],
    [⟨5, 11, 5, [(10, .north)]⟩, ⟨11, 0, 6, []⟩, ⟨0, 9, 4, [(1, .south)]⟩, ⟨9, 4, 0, [(7, .north)]⟩, ⟨4, 8, 1, [(7, .north)]⟩, ⟨8, 2, 3, []⟩, ⟨2, 6, 2, [(3, .south)]⟩]⟩,
  -- NWESESWENEN
  ⟨[.north, .west, .east, .south, .east, .south, .west, .east, .north, .east, .north],
    [⟨7, 9, 3, [(8, .north)]⟩, ⟨9, 1, 5, []⟩, ⟨1, 3, 4, [(2, .south)]⟩, ⟨3, 0, 1, [(2, .south)]⟩, ⟨0, 10, 6, []⟩, ⟨10, 4, 2, [(8, .north)]⟩, ⟨4, 6, 0, [(5, .north)]⟩]⟩,
  -- NWESESWENES
  ⟨[.north, .west, .east, .south, .east, .south, .west, .east, .north, .east, .south],
    [⟨4, 6, 2, [(5, .north)]⟩, ⟨6, 1, 3, []⟩, ⟨1, 3, 1, [(2, .south)]⟩, ⟨3, 0, 0, [(2, .south)]⟩, ⟨0, 11, 6, []⟩, ⟨11, 7, 5, [(10, .north)]⟩, ⟨7, 9, 4, [(8, .south)]⟩]⟩,
  -- NWESESWESEN
  ⟨[.north, .west, .east, .south, .east, .south, .west, .east, .south, .east, .north],
    [⟨4, 6, 2, [(5, .north)]⟩, ⟨6, 1, 5, []⟩, ⟨1, 3, 4, [(2, .south)]⟩, ⟨3, 0, 3, [(2, .south)]⟩, ⟨0, 11, 6, []⟩, ⟨11, 7, 1, [(10, .south)]⟩, ⟨7, 9, 0, [(8, .north)]⟩]⟩,
  -- NWESESWESES
  ⟨[.north, .west, .east, .south, .east, .south, .west, .east, .south, .east, .south],
    [⟨3, 6, 0, [(5, .north)]⟩, ⟨6, 1, 5, []⟩, ⟨1, 4, 4, [(2, .south)]⟩, ⟨4, 0, 3, [(2, .south)]⟩, ⟨0, 9, 6, []⟩, ⟨9, 7, 2, [(8, .south)]⟩, ⟨7, 10, 1, [(8, .south)]⟩]⟩,
  -- NWESESWSWEN
  ⟨[.north, .west, .east, .south, .east, .south, .west, .south, .west, .east, .north],
    [⟨6, 9, 0, [(8, .north)]⟩, ⟨9, 3, 4, []⟩, ⟨3, 7, 3, [(5, .south)]⟩, ⟨7, 2, 2, [(5, .south)]⟩, ⟨2, 11, 5, [(10, .south)]⟩, ⟨11, 0, 6, []⟩, ⟨0, 4, 1, [(1, .north)]⟩]⟩,
  -- NWESWSWENEN
  ⟨[.north, .west, .east, .south, .west, .south, .west, .east, .north, .east, .north],
    [⟨8, 10, 4, [(9, .north)]⟩, ⟨10, 0, 6, []⟩, ⟨0, 3, 2, [(2, .south)]⟩, ⟨3, 1, 3, [(2, .south)]⟩, ⟨1, 7, 5, []⟩, ⟨7, 4, 1, [(5, .north)]⟩, ⟨4, 6, 0, [(5, .north)]⟩]⟩,
  -- NWESWSWENES
  ⟨[.north, .west, .east, .south, .west, .south, .west, .east, .north, .east, .south],
    [⟨9, 11, 3, [(10, .north)]⟩, ⟨11, 0, 6, []⟩, ⟨0, 6, 2, [(2, .south)]⟩, ⟨6, 1, 4, [(2, .south)]⟩, ⟨1, 8, 5, []⟩, ⟨8, 3, 1, [(7, .north)]⟩, ⟨3, 5, 0, [(4, .south)]⟩]⟩,
  -- NWESWSWESEN
  ⟨[.north, .west, .east, .south, .west, .south, .west, .east, .south, .east, .north],
    [⟨9, 11, 4, [(10, .north)]⟩, ⟨11, 0, 6, []⟩, ⟨0, 3, 2, [(2, .south)]⟩, ⟨3, 1, 3, [(2, .south)]⟩, ⟨1, 8, 5, []⟩, ⟨8, 4, 1, [(7, .south)]⟩, ⟨4, 6, 0, [(5, .north)]⟩]⟩,
  -- NWESWSWESES
  ⟨[.north, .west, .east, .south, .west, .south, .west, .east, .south, .east, .south],
    [⟨7, 10, 0, [(8, .north)]⟩, ⟨10, 0, 6, []⟩, ⟨0, 3, 3, [(2, .south)]⟩, ⟨3, 1, 4, [(2, .south)]⟩, ⟨1, 6, 5, []⟩, ⟨6, 4, 2, [(5, .south)]⟩, ⟨4, 9, 1, [(5, .south)]⟩]⟩
  ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem diagrams3_checked : diagrams3.all diagramOk = true := by
  decide +kernel

def diagrams : List (List Junction × List RayDiagram.Run) :=
  diagrams0 ++ diagrams1 ++ diagrams2 ++ diagrams3

theorem diagrams_checked : diagrams.all
    (fun (word, runs) => (RayDiagram.word runs == word) && RayDiagram.check runs) = true := by
  change (diagrams0 ++ diagrams1 ++ diagrams2 ++ diagrams3).all diagramOk = true
  simp only [List.all_append, diagrams0_checked, diagrams1_checked,
    diagrams2_checked, diagrams3_checked, Bool.and_self]

end MapFolding.GluingCandidate.FiveRayCertificatesInternal
