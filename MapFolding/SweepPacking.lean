import Mathlib.Data.Finset.Card

/-! Lay intervals along a line, respecting required adjacencies and
boundary contacts. Peel off a pinned interval first, or any free end
if there are no pins. Its former neighbour inherits the pin. -/

namespace MapFolding.RayDiagram.Sweep.Packing

variable {α : Type} {S : Finset α} {J : Bool → α → α → Prop} {P : Bool → α → Prop}
    {x y : α} {d : Bool}

structure Rules (S : Finset α) (J : Bool → α → α → Prop) (P : Bool → α → Prop) : Prop where
  rev : ∀ ⦃d x y⦄, x ∈ S → y ∈ S → J d x y → J (!d) y x
  diff : ∀ ⦃d x y⦄, x ∈ S → y ∈ S → J d x y → x ≠ y
  unique : ∀ ⦃d x y z⦄, x ∈ S → y ∈ S → z ∈ S → J d x y → J d x z → y = z
  single : ∀ ⦃d x y⦄, x ∈ S → y ∈ S → P d x → P d y → x = y
  blocked : ∀ ⦃d x y⦄, x ∈ S → y ∈ S → P d x → J d x y → False
  free : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, ∃ d, ∀ y ∈ T, ¬ J d x y
  connected : ∀ T ⊆ S, T.Nonempty → T ≠ S →
    ∃ x ∈ T, ∃ d, P d x ∨ ∃ y ∈ S, y ∉ T ∧ J d x y

structure End (S : Finset α) (J : Bool → α → α → Prop) (P : Bool → α → Prop)
    (x : α) (d : Bool) : Prop where
  mem : x ∈ S
  free : ∀ y ∈ S, ¬ J d x y
  pins : ∀ y ∈ S, P d y → y = x

theorem Rules.pick (h : Rules S J P) (ne : S.Nonempty) : ∃ x d, End S J P x d := by
  by_cases pin : ∃ x ∈ S, ∃ d, P d x
  · obtain ⟨x,hx,d,p⟩ := pin
    exact ⟨x,d,hx,fun _ hy => h.blocked hx hy p,fun _ hy q => h.single hy hx q p⟩
  obtain ⟨x,hx,d,f⟩ := h.free _ (by rfl) ne
  exact ⟨x,d,hx,f,fun y hy p => (pin ⟨y,hy,d,p⟩).elim⟩

variable [DecidableEq α]

theorem End.other (e : End S J P x d) {f : Bool} (m : y ∈ S.erase x) (p : P f y) :
    f = !d := by
  have ⟨ne,my⟩ := Finset.mem_erase.mp m
  have h : f ≠ d := by rintro rfl; exact ne (e.pins y my p)
  cases f <;> cases d <;> simp_all

omit [DecidableEq α] in
theorem End.back (e : End S J P x d) {f : Bool} (m : y ∈ S) (l : J f x y) :
    f = !d := by
  have h : f ≠ d := by rintro rfl; exact e.free y m l
  cases f <;> cases d <;> simp_all

theorem Rules.peel (h : Rules S J P) (e : End S J P x d) :
    Rules (S.erase x) J (fun f y => P f y ∨ J f y x) := by
  have sub := Finset.erase_subset x S
  have mix {f : Bool} {a b : α} (ma : a ∈ S.erase x) (mb : b ∈ S.erase x)
      (pa : P f a) (l : J f b x) : False := by
    have eq := e.other ma pa
    subst f
    have r := h.rev (sub mb) e.mem l
    rw [Bool.not_not] at r
    exact e.free _ (sub mb) r
  refine ⟨fun _ _ _ a b => h.rev (sub a) (sub b),fun _ _ _ a b => h.diff (sub a) (sub b),
    fun _ _ _ _ a b c => h.unique (sub a) (sub b) (sub c),?_,?_,
    fun T t => h.free T (t.trans sub),?_⟩
  · intro f a b ma mb pa pb
    rcases pa with pa | la <;> rcases pb with pb | lb
    · exact h.single (sub ma) (sub mb) pa pb
    · exact (mix ma mb pa lb).elim
    · exact (mix mb ma pb la).elim
    · exact h.unique e.mem (sub ma) (sub mb) (h.rev (sub ma) e.mem la) (h.rev (sub mb) e.mem lb)
  · intro f a b ma mb pa l
    exact pa.elim (fun p => h.blocked (sub ma) (sub mb) p l)
      (fun k => (Finset.mem_erase.mp mb).1 (h.unique (sub ma) (sub mb) e.mem l k))
  · intro T t ne _
    have out : x ∉ T := fun m => Finset.notMem_erase _ _ (t m)
    obtain ⟨a,ma,f,p | ⟨b,mb,nb,l⟩⟩ := h.connected T (t.trans sub) ne (by rintro rfl; exact out e.mem)
    · exact ⟨a,ma,f,.inl (.inl p)⟩
    by_cases eq : b = x
    · exact ⟨a,ma,f,.inl (.inr (eq ▸ l))⟩
    exact ⟨a,ma,f,.inr ⟨b,Finset.mem_erase.mpr ⟨eq,mb⟩,nb,l⟩⟩

theorem Rules.both (h : Rules S J P) (e : End S J P x d) (p : P (!d) x) :
    S.erase x = ∅ := by
  by_contra non
  have sub := Finset.erase_subset x S
  obtain ⟨a,ma,f,q | ⟨b,mb,nb,l⟩⟩ := h.connected _ sub (Finset.ne_empty_iff_nonempty.mp non)
    (Finset.erase_ssubset e.mem).ne
  · rw [e.other ma q] at q
    exact (Finset.mem_erase.mp ma).1 (h.single (sub ma) e.mem q p)
  have eq : b = x := by_contra fun ne => nb (Finset.mem_erase.mpr ⟨ne,mb⟩)
  subst b
  have r := h.rev (sub ma) mb l
  rw [e.back (sub ma) r] at r
  exact h.blocked mb (sub ma) p r

def border (n : Nat) (d : Bool) := if d then n else 0

structure Layout (S : Finset α) (J : Bool → α → α → Prop) (P : Bool → α → Prop)
    (W : α → Nat) (n : Nat) (pos : α → Nat) : Prop where
  empty : S = ∅ → n = 0
  bound : ∀ x ∈ S, pos x + W x ≤ n
  apart : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ y → pos x + W x ≤ pos y ∨ pos y + W y ≤ pos x
  link : ∀ ⦃f x y⦄, x ∈ S → y ∈ S → J f x y →
    pos x + border (W x) f = pos y + border (W y) (!f)
  pinned : ∀ ⦃f x⦄, x ∈ S → P f x → pos x + border (W x) f = border n f

omit [DecidableEq α] in
theorem Rules.pack (h : Rules S J P) (W : α → Nat) : ∃ n pos, Layout S J P W n pos := by
  classical
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨x,d,e⟩ := h.pick ne
      obtain ⟨n,pos,L⟩ := ih _ (Finset.erase_ssubset e.mem) (h.peel e)
      let z := fun a => if a = x then border n d else pos a + border (W x) (!d)
      have atX : z x = border n d := ite_eq_left rfl
      have shift {a} (m : a ∈ S.erase x) : z a = pos a + border (W x) (!d) :=
        ite_eq_right (Finset.mem_erase.mp m).1
      have split {a} (m : a ∈ S) : a = x ∨ a ∈ S.erase x :=
        or_iff_not_imp_left.mpr fun k => Finset.mem_erase.mpr ⟨k,m⟩
      have contact {f a} (m : a ∈ S.erase x) (l : J f x a) :
          z x + border (W x) f = z a + border (W a) (!f) := by
        have ma := Finset.mem_of_mem_erase m
        have eq := e.back ma l
        subst f
        have p := L.pinned m (.inr (h.rev e.mem ma l))
        rw [atX,shift m]
        cases d <;> simp [border] at p ⊢ <;> omega
      refine ⟨n + W x,z,fun empty => (ne.ne_empty empty).elim,?_,?_,?_,?_⟩
      · intro a ma
        rcases split ma with rfl | m
        · rw [atX]; cases d <;> simp [border]
        rw [shift m]
        have := L.bound _ m
        cases d <;> simp [border] <;> omega
      · intro a b ma mb diff
        rcases split ma with eq | m <;> rcases split mb with eq' | k
        · exact (diff (eq.trans eq'.symm)).elim
        · rw [eq,atX,shift k]
          have := L.bound _ k
          cases d <;> simp [border] ; omega
        · rw [eq',atX,shift m]
          have := L.bound _ m
          cases d <;> simp [border] ; omega
        · rw [shift m,shift k]
          have := L.apart m k diff
          omega
      · intro f a b ma mb l
        rcases split ma with eq | m <;> rcases split mb with eq' | k
        · exact (h.diff ma mb l (eq.trans eq'.symm)).elim
        · subst a; exact contact k l
        · subst b; simpa only [Bool.not_not] using (contact m (h.rev ma mb l)).symm
        · rw [shift m,shift k]
          have := L.link m k l
          omega
      · intro f a ma p
        rcases split ma with eq | m
        · subst a
          rw [atX]
          by_cases same : f = d
          · subst f; cases d <;> simp [border]
          have eq : f = !d := by cases f <;> cases d <;> simp_all
          subst f
          have := L.empty (h.both e p)
          cases d <;> simp [border,this]
        · have eq := e.other m p
          subst f
          have := L.pinned m (.inl p)
          rw [shift m]
          cases d <;> simp [border] at this ⊢ <;> omega
    · have eq := Finset.not_nonempty_iff_eq_empty.mp ne
      subst S
      exact ⟨0,fun _ => 0,by constructor <;> simp⟩

end MapFolding.RayDiagram.Sweep.Packing
