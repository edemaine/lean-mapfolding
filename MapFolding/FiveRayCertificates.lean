import MapFolding.IndexedDiagramSAT
import MapFolding.CertificateFile
import MapFolding.RayReflection
import MapFolding.TerminalTurn

/-! Ray-diagram witnesses and static refutations for the five-ray reduction. -/

namespace MapFolding.GluingCandidate

open Cslib.Logic.PL

private def fiveRayDiagrams : List (List Junction × List RayDiagram.Run) := [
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
    [⟨4, 6, 2, [(5, .north)]⟩, ⟨6, 3, 1, [(5, .north)]⟩, ⟨3, 9, 3, [(7, .south), (8, .south)]⟩, ⟨9, 0, 4, []⟩, ⟨0, 2, 0, [(1, .north)]⟩]⟩,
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
    [⟨1, 7, 3, [(5, .north)]⟩, ⟨7, 2, 2, [(5, .north)]⟩, ⟨2, 4, 1, [(3, .south)]⟩, ⟨4, 0, 0, [(3, .south)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 6, 4, [(8, .south)]⟩]⟩,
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
    [⟨7, 10, 1, [(8, .north), (9, .south)]⟩, ⟨10, 0, 5, []⟩, ⟨0, 3, 0, [(2, .south)]⟩, ⟨3, 1, 3, [(2, .south)]⟩, ⟨1, 6, 4, []⟩, ⟨6, 4, 2, [(5, .north)]⟩]⟩,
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

private structure FiveRayRefutation where
  word : List Junction
  unsat : ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false word.get)).Satisfiable

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def fiveRayRefutations : List FiveRayRefutation := [
  ⟨[.north, .east, .south, .east, .north, .east, .north, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESENENWEN"⟩,
  ⟨[.north, .east, .south, .east, .north, .east, .north, .west, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESENENWES"⟩,
  ⟨[.north, .east, .south, .east, .south, .east, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESESESWEN"⟩,
  ⟨[.north, .east, .south, .east, .south, .east, .south, .west, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESESESWES"⟩,
  ⟨[.north, .east, .south, .east, .south, .east, .south, .west, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESESESWN"⟩,
  ⟨[.north, .east, .south, .north, .west, .east, .north],
    by refute_cnf_file "Certificates/SevenJunctions/NESNWEN-stack"⟩,
  ⟨[.north, .east, .south, .north, .west, .east, .south, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESNWESEN"⟩,
  ⟨[.north, .east, .south, .north, .west, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESNWS"⟩,
  ⟨[.north, .east, .south, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/SevenJunctions/NESSWEN-stack"⟩,
  ⟨[.north, .east, .south, .south, .west, .east, .south],
    by refute_cnf_file "Certificates/SevenJunctions/NESSWES-stack"⟩,
  ⟨[.north, .east, .south, .south, .west, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESSWN"⟩,
  ⟨[.north, .east, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESWEN"⟩,
  ⟨[.north, .east, .south, .west, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESWES"⟩,
  ⟨[.north, .east, .south, .west, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESWN"⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .north],
    by refute_cnf_file "Certificates/SevenJunctions/NESWSEN-stack"⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESWSESEN"⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESWSESWEN"⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .west, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESWSESWES"⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .west, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESWSESWN"⟩,
  ⟨[.north, .east, .south, .west, .south, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESWSN"⟩,
  ⟨[.north, .east, .south, .west, .south, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESWSS"⟩,
  ⟨[.north, .east, .south, .west, .south, .west, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESWSWSWEN"⟩,
  ⟨[.north, .east, .south, .west, .south, .west, .south, .west, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NESWSWSWES"⟩,
  ⟨[.north, .north, .east, .north, .west, .east, .north],
    by refute_cnf_file "Certificates/SevenJunctions/NNENWEN-stack"⟩,
  ⟨[.north, .north, .east, .north, .west, .east, .south],
    by refute_cnf_file "Certificates/SevenJunctions/NNENWES-stack"⟩,
  ⟨[.north, .north, .west, .east, .south, .north, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NNWESNWEN"⟩,
  ⟨[.north, .north, .west, .north, .east, .north, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NNWNENWEN"⟩,
  ⟨[.north, .north, .west, .north, .east, .north, .west, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NNWNENWES"⟩,
  ⟨[.north, .south, .east, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/SevenJunctions/NSESWEN-stack"⟩,
  ⟨[.north, .south, .east, .south, .west, .east, .south],
    by refute_cnf_file "Certificates/SevenJunctions/NSESWES-stack"⟩,
  ⟨[.north, .south, .west, .south, .east, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NSWSESWEN"⟩,
  ⟨[.north, .south, .west, .south, .east, .south, .west, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NSWSESWES"⟩,
  ⟨[.north, .west, .east, .north, .east, .north, .east, .north, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENENENWEN"⟩,
  ⟨[.north, .west, .east, .north, .east, .north, .east, .north, .west, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENENENWES"⟩,
  ⟨[.north, .west, .east, .north, .east, .south, .east, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENESESWEN"⟩,
  ⟨[.north, .west, .east, .north, .east, .south, .east, .south, .west, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENESESWES"⟩,
  ⟨[.north, .west, .east, .north, .north, .north, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENNNWEN"⟩,
  ⟨[.north, .west, .east, .north, .north, .north, .west, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENNNWES"⟩,
  ⟨[.north, .west, .east, .north, .north, .south, .west, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENNSWES"⟩,
  ⟨[.north, .west, .east, .north, .north, .west, .east, .north],
    by refute_cnf_file "Certificates/FourRayCompleteness/NWENNWEN"⟩,
  ⟨[.north, .west, .east, .north, .north, .west, .east, .south],
    by refute_cnf_file "Certificates/FourRayCompleteness/NWENNWES"⟩,
  ⟨[.north, .west, .east, .north, .north, .west, .north, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENNWNES"⟩,
  ⟨[.north, .west, .east, .north, .south, .north, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENSNWEN"⟩,
  ⟨[.north, .west, .east, .north, .south, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENSSWEN"⟩,
  ⟨[.north, .west, .east, .north, .south, .west, .east, .north, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENSWENES"⟩,
  ⟨[.north, .west, .east, .north, .south, .west, .east, .south],
    by refute_cnf_file "Certificates/FourRayCompleteness/NWENSWES"⟩,
  ⟨[.north, .west, .east, .north, .south, .west, .south, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENSWSEN"⟩,
  ⟨[.north, .west, .east, .north, .west, .east, .north],
    by refute_cnf_file "Certificates/SevenJunctions/NWENWEN-stack"⟩,
  ⟨[.north, .west, .east, .north, .west, .east, .south],
    by refute_cnf_file "Certificates/SevenJunctions/NWENWES-stack"⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .east, .north, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENWNENES"⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .east, .north, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENWNENWEN"⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .east, .north, .west, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENWNENWES"⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .east, .south],
    by refute_cnf_file "Certificates/FourRayCompleteness/NWENWNES"⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .west, .north, .west, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENWNWNWES"⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .west, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWENWNWSWEN"⟩,
  ⟨[.north, .west, .east, .south, .east, .north, .east, .north, .west, .east, .south],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWESENENWES"⟩,
  ⟨[.north, .west, .east, .south, .east, .south, .east, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWESESESWEN"⟩,
  ⟨[.north, .west, .east, .south, .south, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWESSSWEN"⟩,
  ⟨[.north, .west, .east, .south, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/FourRayCompleteness/NWESSWEN"⟩,
  ⟨[.north, .west, .east, .south, .south, .west, .south, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWESSWSEN"⟩,
  ⟨[.north, .west, .east, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/SevenJunctions/NWESWEN-stack"⟩,
  ⟨[.north, .west, .east, .south, .west, .south, .east, .north],
    by refute_cnf_file "Certificates/FourRayCompleteness/NWESWSEN"⟩,
  ⟨[.north, .west, .east, .south, .west, .south, .east, .south, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWESWSESEN"⟩,
  ⟨[.north, .west, .east, .south, .west, .south, .east, .south, .west, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWESWSESWEN"⟩,
  ⟨[.north, .west, .south, .east, .south, .west, .south, .east, .north],
    by refute_cnf_file "Certificates/FiveRayCompleteness/NWSESWSEN"⟩
  ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fiveRayDiagrams_checked : fiveRayDiagrams.all
    (fun (word, runs) => (RayDiagram.word runs == word) && RayDiagram.check runs) = true := by
  decide +kernel

private def fiveRayChoices : Array (Array Nat) := #[
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[382, 390, 486, 389, 391, 484, 388, 380, 382, 390, 486, 389, 391, 484, 388, 380],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[872, 864, 157, 157, 110, 110, 856, 848, 808, 800, 108, 108, 167, 167, 792, 784],
  #[],
  #[236, 236, 228, 228, 94, 94, 102, 102, 100, 100, 92, 92, 196, 196, 188, 188],
  #[236, 236, 228, 228, 94, 93, 102, 102, 100, 100, 92, 92, 196, 196, 188, 188],
  #[236, 236, 228, 228, 94, 484, 388, 380, 100, 100, 92, 92, 196, 196, 188, 188],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[252, 244, 94, 102, 100, 92, 495, 421, 423, 493, 94, 102, 100, 92, 220, 212],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[219, 101, 95, 289, 283, 93, 103, 225, 235, 101, 95, 273, 299, 93, 103, 209],
  #[382, 390, 486, 389, 391, 484, 388, 380, 382, 390, 486, 389, 391, 484, 388, 380],
  #[],
  #[],
  #[],
  #[318, 326, 904, 365, 888, 880, 470, 325, 327, 468, 832, 204, 364, 816, 324, 316],
  #[],
  #[],
  #[443, 737, 110, 601, 595, 108, 731, 449, 459, 721, 110, 585, 611, 108, 747, 433],
  #[1712, 1704, 94, 102, 100, 92, 1680, 1672, 1648, 1640, 94, 102, 100, 92, 1616, 1608],
  #[],
  #[912, 422, 101, 101, 95, 95, 494, 896, 840, 492, 93, 93, 103, 103, 420, 824],
  #[],
  #[1728, 1720, 101, 101, 95, 95, 1696, 1688, 1664, 1656, 93, 93, 103, 103, 1632, 1624],
  #[382, 382, 390, 390, 486, 486, 389, 389, 391, 391, 484, 484, 388, 388, 380, 380],
  #[382, 382, 390, 390, 486, 486, 389, 389, 391, 391, 484, 484, 388, 388, 380, 380],
  #[382, 101, 390, 390, 486, 93, 389, 389, 391, 101, 484, 484, 388, 388, 380, 380],
  #[382, 382, 390, 389, 486, 484, 388, 380, 382, 390, 484, 484, 388, 388, 380, 380],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[704, 696, 84, 84, 60, 60, 688, 680, 200, 192, 184, 176, 120, 112, 104, 96],
  #[],
  #[76, 76, 68, 68, 672, 52, 44, 44, 160, 152, 136, 128, 80, 72, 56, 48],
  #[76, 76, 68, 68, 323, 93, 44, 44, 168, 101, 95, 144, 88, 93, 103, 64],
  #[76, 76, 68, 68, 391, 484, 44, 44, 382, 390, 486, 389, 391, 484, 388, 380],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[483, 36, 110, 657, 635, 108, 664, 505, 40, 32, 110, 24, 16, 108, 8, 0],
  #[28, 20, 94, 102, 100, 92, 12, 4, 1144, 1136, 94, 102, 100, 92, 1048, 1040],
  #[],
  #[],
  #[],
  #[1552, 1544, 1536, 1528, 110, 110, 1488, 1480, 1160, 1152, 108, 108, 1128, 1120, 1112, 1104],
  #[],
  #[1520, 1512, 1504, 1496, 94, 94, 102, 102, 100, 100, 92, 92, 1088, 1080, 1064, 1056],
  #[1243, 101, 95, 1329, 94, 93, 102, 102, 100, 100, 92, 92, 1096, 93, 103, 1072],
  #[382, 390, 486, 389, 94, 484, 388, 380, 100, 100, 92, 92, 391, 484, 388, 380],
  #[],
  #[],
  #[],
  #[164, 164, 156, 156, 108, 108, 108, 108, 576, 568, 560, 552, 424, 416, 408, 400],
  #[],
  #[712, 124, 116, 116, 108, 108, 108, 108, 544, 536, 520, 512, 384, 376, 352, 344],
  #[371, 148, 116, 116, 108, 108, 108, 108, 395, 117, 110, 528, 392, 108, 368, 360],
  #[140, 132, 116, 116, 100, 92, 108, 108, 423, 493, 94, 102, 100, 92, 1344, 1336],
  #[],
  #[776, 768, 760, 752, 108, 108, 108, 108, 648, 640, 624, 616, 496, 488, 472, 464],
  #[11, 37, 667, 33, 108, 108, 108, 108, 19, 656, 632, 25, 43, 504, 480, 1],
  #[180, 172, 1600, 1592, 108, 108, 108, 108, 1472, 1464, 1456, 1448, 1408, 1400, 1392, 1384],
  #[744, 736, 728, 720, 108, 108, 108, 108, 608, 600, 592, 584, 456, 448, 440, 432],
  #[1584, 1576, 1568, 1560, 108, 108, 108, 108, 1440, 1432, 1424, 1416, 1376, 1368, 1360, 1352],
  #[1195, 101, 95, 1289, 108, 108, 108, 108, 1219, 101, 95, 1265, 1299, 93, 103, 1185],
  #[382, 390, 486, 389, 108, 108, 108, 108, 382, 390, 486, 389, 391, 484, 388, 380],
  #[],
  #[100, 100, 100, 100, 92, 92, 92, 92, 336, 328, 312, 304, 264, 256, 248, 240],
  #[100, 100, 100, 100, 92, 92, 92, 92, 91, 69, 320, 145, 171, 45, 79, 65],
  #[100, 100, 100, 100, 92, 92, 92, 92, 327, 468, 1312, 1304, 364, 1224, 324, 316],
  #[100, 100, 100, 100, 92, 92, 92, 92, 296, 288, 280, 272, 232, 224, 216, 208],
  #[100, 100, 100, 100, 92, 92, 92, 92, 1280, 1272, 1256, 1248, 1208, 1200, 1176, 1168],
  #[100, 100, 100, 100, 92, 92, 92, 92, 1296, 1288, 110, 1264, 1216, 108, 1192, 1184],
  #[100, 100, 100, 100, 92, 92, 92, 92, 2088, 2080, 94, 102, 100, 92, 2056, 2048],
  #[100, 100, 100, 100, 92, 92, 92, 92, 199, 229, 93, 93, 103, 103, 239, 189],
  #[100, 100, 100, 100, 92, 92, 92, 92, 1320, 492, 93, 93, 103, 103, 420, 1232],
  #[100, 100, 100, 100, 92, 92, 92, 92, 1099, 1328, 93, 93, 103, 103, 1240, 1073],
  #[100, 100, 100, 100, 92, 92, 92, 92, 2104, 2096, 93, 93, 103, 103, 2072, 2064],
  #[100, 100, 100, 100, 92, 92, 92, 92, 391, 391, 484, 484, 388, 388, 380, 380],
  #[100, 100, 100, 100, 92, 92, 92, 92, 391, 391, 484, 484, 388, 388, 380, 380],
  #[100, 100, 100, 100, 92, 92, 92, 92, 391, 101, 484, 484, 388, 388, 380, 380],
  #[100, 100, 100, 100, 92, 92, 92, 92, 382, 390, 484, 484, 388, 388, 380, 380],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[190, 198, 94, 102, 100, 92, 230, 238, 236, 228, 94, 102, 100, 92, 196, 188],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[251, 101, 95, 329, 315, 93, 103, 257, 267, 101, 95, 305, 339, 93, 103, 241],
  #[382, 390, 486, 389, 391, 484, 388, 380, 382, 390, 486, 389, 391, 484, 388, 380],
  #[],
  #[],
  #[],
  #[335, 477, 979, 373, 46, 985, 70, 78, 76, 68, 995, 44, 947, 969, 1003, 929],
  #[],
  #[],
  #[475, 769, 110, 641, 627, 108, 763, 489, 499, 753, 110, 617, 651, 108, 779, 465],
  #[1859, 2001, 94, 102, 100, 92, 1995, 1865, 1875, 1985, 94, 102, 100, 92, 2011, 1849],
  #[],
  #[1019, 516, 117, 117, 110, 110, 118, 1025, 1035, 116, 108, 108, 1032, 1024, 1016, 1008],
  #[],
  #[1779, 1929, 117, 117, 110, 110, 1923, 1785, 1795, 1913, 108, 108, 1811, 1889, 1939, 1769],
  #[423, 423, 493, 493, 94, 94, 102, 102, 100, 100, 92, 92, 843, 897, 915, 825],
  #[423, 423, 493, 493, 94, 94, 102, 102, 100, 100, 92, 92, 2040, 2032, 2024, 2016],
  #[423, 101, 493, 493, 94, 93, 102, 102, 100, 100, 92, 92, 1323, 93, 103, 1233],
  #[382, 390, 493, 389, 94, 484, 388, 380, 100, 100, 92, 92, 391, 484, 388, 380],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[355, 125, 110, 537, 523, 108, 119, 377, 387, 117, 110, 513, 547, 108, 715, 345],
  #[399, 501, 94, 102, 100, 92, 495, 421, 423, 493, 94, 102, 100, 92, 1979, 1841],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[1179, 101, 95, 1273, 1259, 93, 103, 1201, 1211, 101, 95, 1249, 1283, 93, 103, 1169],
  #[382, 390, 486, 389, 391, 484, 388, 380, 382, 390, 486, 389, 391, 484, 388, 380],
  #[],
  #[],
  #[59, 77, 47, 153, 139, 53, 71, 73, 83, 69, 675, 129, 163, 45, 79, 49],
  #[318, 326, 1955, 365, 359, 1961, 470, 325, 327, 468, 1971, 1825, 364, 1945, 324, 316],
  #[],
  #[],
  #[1363, 1577, 110, 1433, 1427, 108, 1571, 1369, 1379, 1561, 110, 1417, 1443, 108, 1587, 1353],
  #[2195, 2281, 94, 102, 100, 92, 2275, 2201, 2211, 2265, 94, 102, 100, 92, 2291, 2185],
  #[191, 237, 101, 101, 95, 95, 231, 197, 199, 229, 93, 93, 103, 103, 239, 189],
  #[2027, 422, 101, 101, 95, 95, 494, 2033, 2043, 492, 93, 93, 103, 103, 420, 2017],
  #[1067, 1513, 101, 101, 95, 95, 1507, 1081, 1091, 1497, 93, 93, 103, 103, 1523, 1057],
  #[2123, 2241, 101, 101, 95, 95, 2235, 2129, 2139, 2225, 93, 93, 103, 103, 2251, 2113],
  #[382, 382, 390, 390, 486, 486, 389, 389, 391, 391, 484, 484, 388, 388, 380, 380],
  #[382, 382, 390, 390, 486, 486, 389, 389, 391, 391, 484, 484, 388, 388, 380, 380],
  #[382, 101, 390, 390, 486, 93, 389, 389, 391, 101, 484, 484, 388, 388, 380, 380],
  #[382, 382, 390, 389, 486, 484, 388, 380, 382, 390, 484, 484, 388, 388, 380, 380],
  #[],
  #[],
  #[],
  #[303, 460, 955, 349, 939, 960, 952, 921, 311, 348, 936, 340, 308, 920, 300, 292],
  #[],
  #[],
  #[411, 165, 110, 569, 563, 108, 159, 417, 427, 157, 110, 553, 579, 108, 167, 401],
  #[190, 198, 94, 102, 100, 92, 230, 238, 236, 228, 94, 102, 100, 92, 196, 188],
  #[],
  #[1000, 476, 69, 69, 992, 984, 976, 968, 944, 372, 45, 45, 79, 79, 332, 928],
  #[],
  #[1747, 1905, 69, 69, 1803, 1881, 1899, 1753, 1763, 1832, 45, 45, 79, 79, 1816, 1737],
  #[327, 327, 468, 468, 835, 881, 907, 817, 364, 364, 891, 205, 324, 324, 316, 316],
  #[327, 327, 468, 468, 1968, 1960, 1952, 1944, 364, 364, 356, 1824, 324, 324, 316, 316],
  #[327, 101, 468, 468, 1315, 93, 103, 1225, 364, 364, 95, 1305, 324, 324, 316, 316],
  #[382, 390, 468, 468, 391, 484, 388, 380, 364, 364, 486, 389, 324, 324, 316, 316],
  #[],
  #[],
  #[107, 697, 691, 193, 187, 61, 86, 113, 123, 84, 60, 177, 203, 681, 707, 97],
  #[1819, 1904, 1896, 1833, 46, 1880, 70, 78, 76, 68, 1800, 44, 1760, 1752, 1744, 1736],
  #[],
  #[],
  #[1395, 173, 110, 1465, 1459, 108, 1603, 1401, 1411, 1593, 110, 1449, 1475, 108, 183, 1385],
  #[431, 452, 94, 102, 100, 92, 444, 437, 284, 276, 94, 102, 100, 92, 268, 260],
  #[795, 865, 859, 801, 110, 110, 158, 166, 164, 156, 108, 108, 811, 849, 875, 785],
  #[1936, 1928, 1920, 1912, 110, 110, 118, 1888, 1808, 116, 108, 108, 1792, 1784, 1776, 1768],
  #[1115, 1545, 1491, 1153, 110, 110, 1539, 1121, 1131, 1529, 108, 108, 1163, 1481, 1555, 1105],
  #[2155, 2256, 2219, 2177, 110, 110, 2216, 2161, 2171, 2176, 108, 108, 2168, 2160, 2152, 2144],
  #[1635, 1721, 1699, 1657, 94, 94, 102, 102, 100, 100, 92, 92, 1667, 1689, 1731, 1625],
  #[2248, 2240, 2232, 2224, 94, 94, 102, 102, 100, 100, 92, 92, 2136, 2128, 2120, 2112],
  #[2075, 101, 95, 2097, 94, 93, 102, 102, 100, 100, 92, 92, 2107, 93, 103, 2065],
  #[382, 390, 486, 389, 94, 484, 388, 380, 100, 100, 92, 92, 391, 484, 388, 380],
  #[],
  #[199, 199, 229, 229, 93, 93, 93, 93, 103, 103, 103, 103, 239, 239, 189, 189],
  #[],
  #[199, 199, 229, 229, 93, 93, 93, 93, 103, 103, 103, 103, 239, 239, 189, 189],
  #[223, 245, 492, 492, 93, 93, 93, 93, 103, 103, 103, 103, 420, 420, 255, 213],
  #[1976, 500, 492, 492, 93, 93, 93, 93, 103, 103, 103, 103, 420, 420, 396, 1840],
  #[1347, 133, 492, 492, 93, 108, 93, 93, 103, 117, 110, 103, 420, 108, 143, 1337],
  #[415, 508, 492, 492, 100, 92, 93, 93, 103, 493, 94, 102, 100, 92, 412, 404],
  #[],
  #[2008, 2000, 1992, 1984, 93, 93, 93, 93, 103, 103, 103, 103, 1872, 1864, 1856, 1848],
  #[1051, 21, 15, 1137, 93, 93, 93, 93, 103, 103, 103, 103, 1147, 5, 31, 1041],
  #[271, 453, 447, 277, 93, 93, 93, 93, 103, 103, 103, 103, 287, 436, 428, 261],
  #[1619, 1705, 1683, 1641, 93, 93, 93, 93, 103, 103, 103, 103, 1651, 1673, 1715, 1609],
  #[2288, 2280, 2272, 2264, 93, 93, 93, 93, 103, 103, 103, 103, 2208, 2200, 2192, 2184],
  #[2059, 101, 95, 2081, 93, 93, 93, 93, 103, 101, 95, 103, 2091, 93, 103, 2049],
  #[382, 390, 486, 389, 93, 484, 388, 380, 382, 390, 486, 389, 391, 484, 388, 380],
  #[391, 391, 391, 391, 484, 484, 484, 484, 388, 388, 388, 388, 380, 380, 380, 380],
  #[391, 391, 391, 391, 484, 484, 484, 484, 388, 388, 388, 388, 380, 380, 380, 380],
  #[391, 77, 47, 391, 484, 484, 484, 484, 388, 388, 388, 388, 380, 380, 380, 380],
  #[318, 326, 391, 365, 484, 484, 484, 484, 388, 388, 388, 388, 364, 380, 324, 316],
  #[391, 391, 391, 391, 484, 484, 484, 484, 388, 388, 388, 388, 380, 380, 380, 380],
  #[391, 391, 391, 391, 484, 484, 484, 484, 388, 388, 388, 388, 380, 380, 380, 380],
  #[391, 391, 110, 391, 484, 108, 484, 484, 388, 388, 388, 388, 380, 108, 380, 380],
  #[391, 391, 94, 102, 100, 92, 484, 484, 388, 388, 388, 388, 100, 92, 380, 380],
  #[191, 237, 101, 101, 484, 484, 484, 484, 388, 388, 388, 388, 380, 380, 380, 380],
  #[391, 422, 101, 101, 484, 484, 484, 484, 388, 388, 388, 388, 380, 380, 380, 380],
  #[391, 391, 101, 101, 484, 484, 484, 484, 388, 388, 388, 388, 380, 380, 380, 380],
  #[391, 391, 101, 101, 484, 484, 484, 484, 388, 388, 388, 388, 380, 380, 380, 380],
  #[382, 382, 390, 390, 484, 484, 484, 484, 388, 388, 388, 388, 380, 380, 380, 380],
  #[382, 382, 390, 390, 484, 484, 484, 484, 388, 388, 388, 388, 380, 380, 380, 380],
  #[382, 101, 390, 390, 484, 484, 484, 484, 388, 388, 388, 388, 380, 380, 380, 380],
  #[382, 382, 390, 389, 484, 484, 388, 380, 388, 388, 388, 388, 380, 380, 380, 380]
  ]

/-- Select the disposition of this fixed sequence of ray labels and turn blocks. -/
def fiveRayChoice (a b c d : Fin 4) (r s t u : Bool) : Nat :=
  let block := ((a.val * 4 + b.val) * 4 + c.val) * 4 + d.val
  let ray := ((r.toNat * 2 + s.toNat) * 2 + t.toNat) * 2 + u.toNat
  (fiveRayChoices[block]?.getD #[])[ray]?.getD 0

def fiveRayOrientedWord (w : List Junction) (choice : Nat) : List Junction :=
  let directed := if choice % 2 = 0 then w else reverseWord w
  if choice / 2 % 2 = 0 then directed else reflectWord directed

private def wordComplete (w : List Junction) : Prop :=
  FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true

private theorem complete_oriented (w : List Junction) (choice : Nat) :
    wordComplete (fiveRayOrientedWord w choice) ↔ wordComplete w := by
  have reverse (u : List Junction) : wordComplete (reverseWord u) ↔ wordComplete u := by
    unfold wordComplete
    rw [solveWordCached_reverseWord, ← flatFoldable_iff_reverseWord false u]
  have reflect (u : List Junction) : wordComplete (reflectWord u) ↔ wordComplete u := by
    unfold wordComplete
    rw [solveWordCached_reflectWord, ← flatFoldable_iff_reflectWord false u]
  by_cases direction : choice % 2 = 0 <;> by_cases side : choice / 2 % 2 = 0 <;>
    simp [fiveRayOrientedWord, direction, side, reflect, reverse]

/-- Check the chosen certificate after reversing or reflecting the word.
The third bit chooses a diagram or a refuted factor, with the index above it. -/
def fiveRayCertified (w : List Junction) (choice : Nat) : Bool :=
  let word := fiveRayOrientedWord w choice
  if choice / 4 % 2 = 0 then (fiveRayDiagrams[choice / 8]?).any (fun d => d.1 == word)
  else (fiveRayRefutations[choice / 8]?).any (fun c => decide (c.word <:+: word))

theorem complete_of_fiveRayCertified {w : List Junction} {choice : Nat}
    (certified : fiveRayCertified w choice = true)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true := by
  apply (complete_oriented w choice).mp _ folded
  let word := fiveRayOrientedWord w choice
  change wordComplete word
  unfold fiveRayCertified at certified
  split at certified
  · cases entry : fiveRayDiagrams[choice / 8]? with
    | none => simp [entry] at certified
    | some d =>
      have read : d.1 = word := by simpa only [entry, Option.any_some, beq_iff_eq] using certified
      obtain ⟨bound, hit⟩ := List.getElem?_eq_some_iff.mp entry
      have mem : d ∈ fiveRayDiagrams := List.mem_iff_getElem.mpr ⟨choice / 8, bound, hit⟩
      obtain ⟨same, checked⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fiveRayDiagrams_checked d mem)
      exact fun _ => (AcceptedGap.solveWordCached_iff_diagram _).mpr
        ⟨d.2, (beq_iff_eq.mp same).trans read, checked⟩
  · cases entry : fiveRayRefutations[choice / 8]? with
    | none => simp [entry] at certified
    | some c =>
      have fact : c.word <:+: word := by
        simpa only [entry, Option.any_some, decide_eq_true_eq] using certified
      obtain ⟨leading, trailing, read⟩ := fact
      rw [← read, List.append_assoc]
      exact fun layout => (c.unsat ((DiagramSAT.stackProblem_satisfiable_iff _).mpr
        (flatFoldable_of_factor false leading c.word trailing layout))).elim

end MapFolding.GluingCandidate
