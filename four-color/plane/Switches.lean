import Minor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D I : Type} {G : Hypermap D} {b : D → Bool} {u v : D → Digit}


/-- Controls can be shared even by different connected components.
    An active edge and all incident active edges must use the same control. -/
structure Grouped (G : Hypermap D) (u : D → Digit) (j : D → I) : Prop where
  across : ∀ x, u x ≠ 0 → j (G.edge x) = j x
  next : ∀ x, u x ≠ 0 → u (G.node x) ≠ 0 → j (G.node x) = j x

def scale (u : D → Digit) (j : D → I) (s : I → Digit) (x : D) := u x * s (j x)

lemma units : ∀ a b : Digit, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
lemma sign_inverse : ∀ a b : Digit, a ≠ 0 → a * (a * b) = b := by decide

lemma same_support {j : D → I} {s : I → Digit} (hs : Live s) (x : D) :
    scale u j s x = 0 ↔ u x = 0 := by
  constructor
  · intro h
    by_contra ne
    exact units _ _ ne (hs _) h
  · intro h
    rw [scale,h,zero_mul]

theorem vary_flux (hu : Flux G b u) {j : D → I} (hj : Grouped G u j)
    {s : I → Digit} (hs : Live s) : Flux G b (scale u j s) := by
  constructor
  · intro x
    unfold scale
    rw [hu.reverse,neg_mul]
    by_cases h : u x = 0
    · simp [h]
    · rw [hj.across _ h]
  · intro x
    exact (same_support hs x).trans (hu.silent x)
  · intro x h1 h2
    have e1 := mt (same_support hs x).mpr h1
    have e2 := mt (same_support hs (G.node x)).mpr h2
    unfold scale
    rw [hu.meet _ e1 e2,hj.next _ e1 e2]

/-- Minimal synchronization relation. No link is required for a silent dart. -/
def tie (G : Hypermap D) (u : D → Digit) (x y : D) : Prop :=
  u x ≠ 0 ∧ (G.edge x = y ∨ G.node x = y ∧ u y ≠ 0)

def bonds (G : Hypermap D) (u : D → Digit) (x y : D) := tie G u x y ∨ tie G u y x

theorem bond_sym (G : Hypermap D) (u : D → Digit) : ConnectSym (bonds G u) :=
  connectSym_of_rev (fun _ _ h => connect_of_rel h.symm)

def switches (G : Hypermap D) (u : D → Digit) := block (bonds G u)

theorem switch_grouped (G : Hypermap D) (u : D → Digit) :
    Grouped G u (switches G u) := by
  constructor
  · intro x hx
    exact ((block_eq (bond_sym G u) _ _).mpr (connect_of_rel (Or.inl ⟨hx,Or.inl rfl⟩))).symm
  · intro x hx hy
    exact ((block_eq (bond_sym G u) _ _).mpr
      (connect_of_rel (Or.inl ⟨hx,Or.inr ⟨rfl,hy⟩⟩))).symm

def ratio (u v : D → Digit) (x : D) := if u x = 0 then (1 : Digit) else u x * v x

lemma Flux.support (hu : Flux G b u) (hv : Flux G b v) (x : D) : u x = 0 ↔ v x = 0 :=
  (hu.silent x).trans (hv.silent x).symm

theorem ratio_step (hu : Flux G b u) (hv : Flux G b v) (x y : D) (h : tie G u x y) :
    ratio u v x = ratio u v y := by
  rcases h with ⟨hx,rfl|⟨rfl,hy⟩⟩
  · simp [ratio,hx,hu.reverse,hv.reverse]
  · have h1 := mt (hu.support hv x).mpr hx
    have h2 := mt (hu.support hv _).mpr hy
    simp only [ratio,hu.meet _ hx hy,hv.meet _ h1 h2]

/-- All arrow assignments above one fixed pin set are obtained this way.
    The dummy switches on silent darts may be ignored. -/
theorem reach_flux (hu : Flux G b u) (hv : Flux G b v) :
    ∃ s, Live s ∧ scale u (switches G u) s = v := by
  let j := surjInv (block_surj (bonds G u))
  let s := fun t => ratio u v (j t)
  have inv {x y : D} (h : connect (bonds G u) x y) : ratio u v x = ratio u v y := by
    induction h with
    | refl => rfl
    | tail _ e ih =>
      rw [ih]
      exact Or.elim e (ratio_step hu hv _ _) (fun r => (ratio_step hu hv _ _ r).symm)
  have rd (x : D) : s (switches G u x) = ratio u v x :=
    inv ((block_eq (bond_sym G u) _ _).mp (surjInv_eq (block_surj _) _))
  refine ⟨s,?_,?_⟩
  · intro i
    unfold s ratio
    split
    next => decide
    next h => exact units _ _ h (mt (hu.support hv _).mpr h)
  · funext x
    rw [scale,rd,ratio]
    split
    next e => rw [e,(hu.support hv x).mp e,zero_mul]
    next e => exact sign_inverse _ _ e

end Xinghan.Plane
