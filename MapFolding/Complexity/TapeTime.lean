import MapFolding.ThreeRows.FormulaTape
import MapFolding.Complexity.Triples
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
Polynomial-time computability of `ThreeRows.Bounded.formulaTape` on
`MapFolding.Triples.Input × Nat × Nat × Nat`, using binary variable-name
equality (`encNat`, without unary conversion) and unary indices (`encUnary`).
-/

namespace ThreeRows.Bounded

open Turing.MultiTapeTM Cslib.Complexity

private def defaultClause : MapFolding.Triples.Clause :=
  MapFolding.Triples.ofTriple ((0, false), (0, false), (0, false))

private theorem raw_eq (s : MapFolding.Triples.Input) (j a : Nat) :
    raw s j a =
      let t := MapFolding.Triples.toTriple (s.getD j defaultClause)
      if a = 0 then t.1 else if a = 1 then t.2.1 else if a = 2 then t.2.2 else (0, false) := by
  dsimp only
  by_cases hj : j < s.length
  · have hget : s.getD j defaultClause = s.get ⟨j, hj⟩ := by
      simp [List.getD_eq_getElem?_getD, hj]
    rw [hget]
    rcases a with _ | _ | _ | a
    · simp [raw, ThreeRows.Source.literal, MapFolding.Triples.toTriple, hj]
    · simp [raw, ThreeRows.Source.literal, MapFolding.Triples.toTriple, hj]
    · simp [raw, ThreeRows.Source.literal, MapFolding.Triples.toTriple, hj]
    · simp [raw]
  · have hget : s.getD j defaultClause = defaultClause := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      rfl
    rw [hget]
    rcases a with _ | _ | _ | a <;> simp [raw, defaultClause, hj]

private theorem names_eq_flatMap (s : MapFolding.Triples.Input) :
    ThreeRows.Source.names s =
      s.flatMap fun c => [(c.get 0).1, (c.get 1).1, (c.get 2).1] := by
  unfold ThreeRows.Source.names ThreeRows.Source.literal
  have h3 : List.finRange 3 = [0, 1, 2] := by decide
  simp only [h3, List.map_cons, List.map_nil]
  have hmap : (List.finRange s.length).map s.get = s := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  conv_rhs => rw [← hmap]
  rw [List.flatMap_map]

private theorem raw_cons_succ (c : MapFolding.Triples.Clause)
    (rest : MapFolding.Triples.Input) (j a : Nat) :
    raw (c :: rest) (j + 1) a = raw rest j a := by
  by_cases h : j < rest.length ∧ a < 3
  · simp [raw, h, ThreeRows.Source.literal]
  · simp [raw, h]

private theorem names_getElem?_of_lt (s : MapFolding.Triples.Input) :
    ∀ (k : Nat), k < 3 * s.length →
      (ThreeRows.Source.names s)[k]? = some (raw s (k / 3) (k % 3)).1 := by
  induction s with
  | nil =>
    intro k hk
    simp at hk
  | cons c rest ih =>
    intro k hk
    rw [names_eq_flatMap, List.flatMap_cons]
    rcases k with _ | _ | _ | k
    · simp [raw, ThreeRows.Source.literal]
    · simp [raw, ThreeRows.Source.literal]
    · simp [raw, ThreeRows.Source.literal]
    · have hk' : k < 3 * rest.length := by
        simp only [List.length_cons] at hk
        omega
      have hstep :
          ([(c.get 0).1, (c.get 1).1, (c.get 2).1] ++
            rest.flatMap fun c => [(c.get 0).1, (c.get 1).1, (c.get 2).1])[k + 3]? =
            (ThreeRows.Source.names rest)[k]? := by
        rw [names_eq_flatMap]
        rfl
      rw [hstep, ih k hk']
      have hdiv : (k + 3) / 3 = k / 3 + 1 := by omega
      have hmod : (k + 3) % 3 = k % 3 := by omega
      rw [hdiv, hmod, raw_cons_succ]

private theorem formulaTape_two_eq (s : MapFolding.Triples.Input) (j a k : Nat) :
    formulaTape s 2 j a k =
      (if decide (k < 3 * s.length) then
        decide ((raw s (k / 3) (k % 3)).1 = (raw s j a).1)
      else false).toNat := by
  dsimp only [formulaTape]
  by_cases hk : k < 3 * s.length
  · rw [names_getElem?_of_lt s k hk]
    by_cases heq : (raw s (k / 3) (k % 3)).1 = (raw s j a).1
    · simp [hk, heq]
    · simp [hk, heq]
  · have hnone : (ThreeRows.Source.names s)[k]? = none :=
      List.getElem?_eq_none (by rw [ThreeRows.Source.size]; omega)
    simp [hk, hnone]

private theorem computableInPolyTime_raw {γ : Type} {encIn : γ ↪ List Bool}
    {fs : γ → MapFolding.Triples.Input} {fj fa : γ → Nat}
    (hs : ComputableInPolyTime fs encIn MapFolding.Triples.encInput)
    (hj : ComputableInPolyTime fj encIn encUnary)
    (ha : ComputableInPolyTime fa encIn encUnary) :
    ComputableInPolyTime (fun x => raw (fs x) (fj x) (fa x))
      encIn MapFolding.Triples.encLiteral := by
  have hc : ComputableInPolyTime (fun x => (fs x).getD (fj x) defaultClause)
      encIn MapFolding.Triples.encClause :=
    ComputableInPolyTime.listGetDWithInput hs hj defaultClause
  have ht : ComputableInPolyTime
      (fun x => MapFolding.Triples.toTriple ((fs x).getD (fj x) defaultClause))
      encIn MapFolding.Triples.encTriple :=
    MapFolding.Triples.computableInPolyTime_toTriple.comp hc
  have ht0 : ComputableInPolyTime
      (fun x => (MapFolding.Triples.toTriple ((fs x).getD (fj x) defaultClause)).1)
      encIn MapFolding.Triples.encLiteral := ht.fst'
  have ht1 : ComputableInPolyTime
      (fun x => (MapFolding.Triples.toTriple ((fs x).getD (fj x) defaultClause)).2.1)
      encIn MapFolding.Triples.encLiteral := ht.snd'.fst'
  have ht2 : ComputableInPolyTime
      (fun x => (MapFolding.Triples.toTriple ((fs x).getD (fj x) defaultClause)).2.2)
      encIn MapFolding.Triples.encLiteral := ht.snd'.snd'
  have h0 : ComputableInPolyTime (fun x => decide (fa x = 0)) encIn encBool :=
    ComputableInPolyTime.decide_eq' ha (ComputableInPolyTime.const 0)
  have h1 : ComputableInPolyTime (fun x => decide (fa x = 1)) encIn encBool :=
    ComputableInPolyTime.decide_eq' ha (ComputableInPolyTime.const 1)
  have h2 : ComputableInPolyTime (fun x => decide (fa x = 2)) encIn encBool :=
    ComputableInPolyTime.decide_eq' ha (ComputableInPolyTime.const 2)
  have hraw :=
    ComputableInPolyTime.ite' h0 ht0
      (ComputableInPolyTime.ite' h1 ht1
        (ComputableInPolyTime.ite' h2 ht2 (ComputableInPolyTime.const (0, false))))
  refine hraw.of_enc_eq fun x => ?_
  simp only [decide_eq_true_eq]
  exact congrArg MapFolding.Triples.encLiteral (raw_eq (fs x) (fj x) (fa x))

theorem formulaTape_poly (f : Nat) :
    ComputableInPolyTime
      (fun p : MapFolding.Triples.Input × Nat × Nat × Nat => formulaTape p.1 f p.2.1 p.2.2.1 p.2.2.2)
      (encProd MapFolding.Triples.encInput (encProd encUnary (encProd encUnary encUnary)))
      encUnary := by
  let encP := encProd MapFolding.Triples.encInput (encProd encUnary (encProd encUnary encUnary))
  have hs : ComputableInPolyTime (fun p : MapFolding.Triples.Input × Nat × Nat × Nat => p.1)
      encP MapFolding.Triples.encInput :=
    ComputableInPolyTime.fst MapFolding.Triples.encInput (encProd encUnary (encProd encUnary encUnary))
  have hrest : ComputableInPolyTime (fun p : MapFolding.Triples.Input × Nat × Nat × Nat => p.2)
      encP (encProd encUnary (encProd encUnary encUnary)) :=
    ComputableInPolyTime.snd MapFolding.Triples.encInput (encProd encUnary (encProd encUnary encUnary))
  have hj : ComputableInPolyTime (fun p : MapFolding.Triples.Input × Nat × Nat × Nat => p.2.1)
      encP encUnary := hrest.fst'
  have ha : ComputableInPolyTime (fun p : MapFolding.Triples.Input × Nat × Nat × Nat => p.2.2.1)
      encP encUnary := hrest.snd'.fst'
  have hk : ComputableInPolyTime (fun p : MapFolding.Triples.Input × Nat × Nat × Nat => p.2.2.2)
      encP encUnary := hrest.snd'.snd'
  rcases f with _ | _ | _ | f
  · exact (ComputableInPolyTime.length_list MapFolding.Triples.encClause).comp hs
  · have hraw := computableInPolyTime_raw hs hj ha
    exact ComputableInPolyTime.bool_toUnary.comp hraw.snd'
  · have hlen : ComputableInPolyTime
        (fun p : MapFolding.Triples.Input × Nat × Nat × Nat => p.1.length) encP encUnary :=
      (ComputableInPolyTime.length_list MapFolding.Triples.encClause).comp hs
    have h3len : ComputableInPolyTime
        (fun p : MapFolding.Triples.Input × Nat × Nat × Nat => 3 * p.1.length) encP encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hlen
    have hk_lt : ComputableInPolyTime
        (fun p : MapFolding.Triples.Input × Nat × Nat × Nat => decide (p.2.2.2 < 3 * p.1.length))
        encP encBool :=
      ComputableInPolyTime.unary_lt' hk h3len
    have hk_div : ComputableInPolyTime
        (fun p : MapFolding.Triples.Input × Nat × Nat × Nat => p.2.2.2 / 3) encP encUnary :=
      ComputableInPolyTime.unary_div' hk (ComputableInPolyTime.const 3)
    have hk_mod : ComputableInPolyTime
        (fun p : MapFolding.Triples.Input × Nat × Nat × Nat => p.2.2.2 % 3) encP encUnary :=
      ComputableInPolyTime.unary_mod' hk (ComputableInPolyTime.const 3)
    have hname_k : ComputableInPolyTime
        (fun p : MapFolding.Triples.Input × Nat × Nat × Nat =>
          (raw p.1 (p.2.2.2 / 3) (p.2.2.2 % 3)).1) encP encNat :=
      (computableInPolyTime_raw hs hk_div hk_mod).fst'
    have hname_ja : ComputableInPolyTime
        (fun p : MapFolding.Triples.Input × Nat × Nat × Nat =>
          (raw p.1 p.2.1 p.2.2.1).1) encP encNat :=
      (computableInPolyTime_raw hs hj ha).fst'
    have heq : ComputableInPolyTime
        (fun p : MapFolding.Triples.Input × Nat × Nat × Nat =>
          decide ((raw p.1 (p.2.2.2 / 3) (p.2.2.2 % 3)).1 = (raw p.1 p.2.1 p.2.2.1).1))
        encP encBool :=
      ComputableInPolyTime.decide_eq' hname_k hname_ja
    have hbit : ComputableInPolyTime
        (fun p : MapFolding.Triples.Input × Nat × Nat × Nat =>
          if decide (p.2.2.2 < 3 * p.1.length) then
            decide ((raw p.1 (p.2.2.2 / 3) (p.2.2.2 % 3)).1 = (raw p.1 p.2.1 p.2.2.1).1)
          else false) encP encBool :=
      ComputableInPolyTime.ite' hk_lt heq (ComputableInPolyTime.const false)
    refine (ComputableInPolyTime.bool_toUnary.comp hbit).of_enc_eq fun p => ?_
    exact congrArg encUnary (formulaTape_two_eq p.1 p.2.1 p.2.2.1 p.2.2.2)
  · exact ComputableInPolyTime.const 0

end ThreeRows.Bounded
