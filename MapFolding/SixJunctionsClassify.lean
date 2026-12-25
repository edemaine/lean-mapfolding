import MapFolding.WordReversal
import MapFolding.RayReflection

/-! Pure Boolean classification of all six-junction valley cores with ray
endpoints into the 56 positive words and 34 negative factor patterns. -/

namespace MapFolding.GluingCandidate

open List

namespace SixJunctionsInternal

def positiveBaseWords : List (List Junction) := [
  [.north, .east, .east, .north, .west, .north],
  [.north, .east, .east, .north, .west, .south],
  [.north, .east, .east, .south, .west, .north],
  [.north, .east, .east, .south, .west, .south],
  [.north, .east, .east, .west, .east, .north],
  [.north, .east, .east, .west, .east, .south],
  [.north, .east, .east, .west, .north, .north],
  [.north, .east, .east, .west, .north, .south],
  [.north, .east, .east, .west, .south, .north],
  [.north, .east, .east, .west, .south, .south],
  [.north, .east, .east, .west, .west, .north],
  [.north, .east, .east, .west, .west, .south],
  [.north, .east, .north, .north, .west, .north],
  [.north, .east, .north, .north, .west, .south],
  [.north, .east, .north, .south, .west, .north],
  [.north, .east, .north, .south, .west, .south],
  [.north, .east, .north, .west, .east, .north],
  [.north, .east, .north, .west, .east, .south],
  [.north, .east, .north, .west, .north, .north],
  [.north, .east, .north, .west, .north, .south],
  [.north, .east, .north, .west, .south, .north],
  [.north, .east, .north, .west, .south, .south],
  [.north, .east, .west, .west, .east, .north],
  [.north, .east, .west, .west, .east, .south],
  [.north, .east, .west, .west, .north, .north],
  [.north, .east, .west, .west, .north, .south],
  [.north, .east, .west, .west, .south, .north],
  [.north, .east, .west, .west, .south, .south]]

def positives : List (List Junction) :=
  positiveBaseWords ++ positiveBaseWords.map reflectWord

def negativeWords : List (List Junction) := [
  [.north, .east, .east, .east, .west, .north],
  [.north, .east, .east, .east, .west, .south],
  [.north, .east, .south, .north, .west, .south],
  [.north, .east, .south, .south, .west, .north],
  [.north, .east, .south, .west, .east, .north],
  [.north, .east, .south, .west, .east, .south],
  [.north, .east, .south, .west, .north],
  [.north, .east, .south, .west, .south, .north],
  [.north, .east, .south, .west, .south, .south],
  [.north, .east, .west, .east, .east, .north],
  [.north, .east, .west, .east, .east, .south],
  [.north, .east, .west, .east, .north],
  [.north, .east, .west, .east, .south],
  [.north, .east, .west, .east, .west, .north],
  [.north, .east, .west, .east, .west, .south],
  [.north, .east, .west, .north],
  [.north, .east, .west, .south],
  [.north, .west, .east, .west, .east, .north],
  [.north, .west, .east, .west, .east, .south],
  [.north, .west, .east, .west, .south],
  [.south, .east, .east, .east, .west, .north],
  [.south, .east, .east, .east, .west, .south],
  [.south, .east, .north, .north, .west, .south],
  [.south, .east, .north, .west, .east, .north],
  [.south, .east, .north, .west, .east, .south],
  [.south, .east, .north, .west, .north, .north],
  [.south, .east, .north, .west, .north, .south],
  [.south, .east, .north, .west, .south],
  [.south, .east, .west, .east, .east, .north],
  [.south, .east, .west, .east, .east, .south],
  [.south, .east, .west, .east, .south],
  [.south, .east, .west, .east, .west, .south],
  [.south, .east, .west, .south],
  [.south, .west, .east, .west, .east, .south]]

private def isPrefixBool : List Junction → List Junction → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefixBool as bs

private theorem isPrefix_of_isPrefixBool :
    ∀ {p w : List Junction}, isPrefixBool p w = true → p <+: w
  | [], w, _ => ⟨w, rfl⟩
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    obtain ⟨hab, hrest⟩ := Bool.and_eq_true_iff.mp h
    obtain rfl : a = b := beq_iff_eq.mp hab
    obtain ⟨t, ht⟩ := isPrefix_of_isPrefixBool hrest
    exact ⟨t, by rw [List.cons_append, ht]⟩

def isInfixBool : List Junction → List Junction → Bool
  | p, [] => isPrefixBool p []
  | p, a :: w => isPrefixBool p (a :: w) || isInfixBool p w

theorem isInfix_of_isInfixBool :
    ∀ {p w : List Junction}, isInfixBool p w = true → p <:+: w
  | p, [], h => by
    obtain ⟨t, ht⟩ := isPrefix_of_isPrefixBool h
    exact ⟨[], t, by rw [List.nil_append]; exact ht⟩
  | p, a :: w, h => by
    rcases Bool.or_eq_true_iff.mp h with hp | hi
    · obtain ⟨t, ht⟩ := isPrefix_of_isPrefixBool hp
      exact ⟨[], t, by rw [List.nil_append]; exact ht⟩
    · obtain ⟨s, t, hst⟩ := isInfix_of_isInfixBool hi
      exact ⟨a :: s, t, by rw [List.cons_append, List.cons_append, hst]⟩

def classified (w : List Junction) : Bool :=
  positives.any (fun c => c == w) || negativeWords.any (fun p => isInfixBool p w)

def ray (north : Bool) : Junction := if north then .north else .south

private def hasWest : List Junction → Bool
  | [] => false
  | .west :: _ => true
  | _ :: w => hasWest w

private theorem hasWest_of_mem {w : List Junction} (h : .west ∈ w) : hasWest w = true := by
  induction w with
  | nil => cases h
  | cons a w ih =>
    cases a
    · exact ih ((List.mem_cons.mp h).resolve_left (by decide))
    · exact ih ((List.mem_cons.mp h).resolve_left (by decide))
    · exact ih ((List.mem_cons.mp h).resolve_left (by decide))
    · rfl

private def hasEastWest : List Junction → Bool
  | [] => false
  | .east :: w => hasWest w || hasEastWest w
  | _ :: w => hasEastWest w

private theorem hasEastWest_of_sublist {w : List Junction} (h : [.east, .west] <+ w) :
    hasEastWest w = true := by
  induction w with
  | nil => cases h
  | cons a w ih =>
    cases h with
    | cons _ h =>
      cases a
      · exact ih h
      · exact ih h
      · simp only [hasEastWest, Bool.or_eq_true]
        exact Or.inr (ih h)
      · exact ih h
    | cons_cons _ h =>
      simp only [hasEastWest, Bool.or_eq_true]
      exact Or.inl (hasWest_of_mem (h.subset List.mem_cons_self))

private def allJunctions : List Junction := [.north, .south, .east, .west]

private theorem mem_allJunctions (j : Junction) : j ∈ allJunctions := by
  cases j <;> simp only [allJunctions, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]

private def checkSix (a : Bool) (b : Junction) : Bool :=
  allJunctions.all fun c =>
  allJunctions.all fun d =>
  allJunctions.all fun e =>
  [true, false].all fun f =>
    let word := [ray a, b, c, d, e, ray f]
    !hasEastWest word || classified word || classified (reverseWord word)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSix_fn : checkSix false .north = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSix_fs : checkSix false .south = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSix_fe : checkSix false .east = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSix_fw : checkSix false .west = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSix_tn : checkSix true .north = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSix_ts : checkSix true .south = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSix_te : checkSix true .east = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSix_tw : checkSix true .west = true := by decide +kernel

private theorem checkSix_true (a : Bool) (b : Junction) : checkSix a b = true := by
  cases a <;> cases b
  · exact checkSix_fn
  · exact checkSix_fs
  · exact checkSix_fe
  · exact checkSix_fw
  · exact checkSix_tn
  · exact checkSix_ts
  · exact checkSix_te
  · exact checkSix_tw

theorem all_six_classified (a : Bool) (b c d e : Junction) (f : Bool)
    (valley : [.east, .west] <+ [ray a, b, c, d, e, ray f]) :
    classified [ray a, b, c, d, e, ray f] = true ∨
      classified (reverseWord [ray a, b, c, d, e, ray f]) = true := by
  have h := List.all_eq_true.mp (checkSix_true a b) c (mem_allJunctions c)
  have h := List.all_eq_true.mp h d (mem_allJunctions d)
  have h := List.all_eq_true.mp h e (mem_allJunctions e)
  have hf : f ∈ ([true, false] : List Bool) := by
    cases f <;> simp only [List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
  have h := List.all_eq_true.mp h f hf
  have hew := hasEastWest_of_sublist valley
  simp only [hew, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  exact h

end SixJunctionsInternal

end MapFolding.GluingCandidate
