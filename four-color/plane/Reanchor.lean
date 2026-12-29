import BuildProbe

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {D : Type} [Fintype D] {G : Hypermap D} {k : D → Color}


/-- Shift the name of one colour to zero, leaving the other two fixed. -/
def transposeZero (a t : Color) := if t = a then Color0 else if t = Color0 then a else t

lemma swap_inj : ∀ a : Color, Injective (transposeZero a) := by
  have h : ∀ a b c, transposeZero a b = transposeZero a c → b = c := by decide
  exact fun a _ _ => h a _ _

lemma cross_swap : ∀ a b c : Color, b ≠ Color0 → c ≠ Color0 → b ≠ c →
    transposeZero a b ≠ c := by decide

/-- Mark one starting dart in each connected component. -/
structure Origins (G : Hypermap D) (σ : D → D) : Prop where
  localTo : ∀ x, G.gcomp (σ x) x
  same : ∀ {x y}, G.gcomp x y → σ x = σ y

def inside (G : Hypermap D) (k : D → Color) (σ : D → D) (x : D) :=
  connect (gate G (blank k)) (σ x) x

variable {σ : D → D}

omit [Fintype D] in
lemma inside_along (hs : Origins G σ) {x y : D} (hx : inside G k σ x)
    (p : connect (gate G (blank k)) x y) : inside G k σ y := by
  unfold inside
  rw [← hs.same (connect_mono (fun _ _ => gate_base) p)]
  exact connect_trans hx p

omit [Fintype D] in
lemma separate_zero (hs : Origins G σ)
    (x : D) (hx : inside G k σ x) (hy : ¬ inside G k σ (G.edge x)) :
    k x ≠ Color0 ∧ k (G.edge x) ≠ Color0 := by
  have forbid : ¬ (blank k x = true ∨ blank k (G.edge x) = true) :=
    fun he => hy (inside_along hs hx (connect_of_rel (Or.inr ⟨rfl,he⟩)))
  simpa [blank] using forbid

def swap_out (G : Hypermap D) (k : D → Color) (σ : D → D) (a : Color) (x : D) :=
  if inside G k σ x then k x else transposeZero a (k x)

/-- All original colours on the reached part are preserved. Every edge
    crossing its frontier had two distinct nonzero endpoint colours. -/
theorem outside_colouring (h : G.Plain) (hs : Origins G σ) (hk : G.Coloring k)
    (a : Color) : G.Coloring (swap_out G k σ a) := by
  constructor
  · intro x
    unfold swap_out
    by_cases hx : inside G k σ x <;> by_cases he : inside G k σ (G.edge x)
    · simpa only [ite_eq_left hx,ite_eq_left he] using hk.1 x
    · rw [ite_eq_left hx,ite_eq_right he]
      have hh := separate_zero hs x hx he
      exact cross_swap a _ _ hh.2 hh.1 (hk.1 _)
    · rw [ite_eq_right hx,ite_eq_left he]
      have hh := separate_zero hs (G.edge x) he (by rwa [G.plain_eq h])
      rw [G.plain_eq h] at hh
      exact Ne.symm (cross_swap a _ _ hh.2 hh.1 (hk.1 _).symm)
    · rw [ite_eq_right hx,ite_eq_right he]
      exact fun e => hk.1 x (swap_inj a e)
  · intro x
    have iff : inside G k σ x ↔ inside G k σ (G.face x) := by
      have p : connect (gate G (blank k)) x (G.face x) := connect_of_rel (Or.inl rfl)
      exact ⟨fun hx => inside_along hs hx p,fun he => inside_along hs he (gate_sym h _ _ _ p)⟩
    unfold swap_out
    simp only [← iff,hk.2]

omit [Fintype D] in
lemma maintain_inside (hs : Origins G σ) {k' : D → Color}
    (keep : ∀ x, inside G k σ x → k' x = k x)
    {x : D} (hx : inside G k σ x) : inside G k' σ x := by
  have path {r t : D} (hr : inside G k σ r) (p : connect (gate G (blank k)) r t) :
      connect (gate G (blank k')) r t := by
    induction p with
    | refl => exact connect_refl _
    | @tail v w p e ih =>
      have hv := inside_along hs hr p
      have hw := inside_along hs hv (connect_of_rel e)
      apply connect_trans ih
      apply connect_of_rel
      unfold gate blank at *
      rw [keep _ hv,keep _ hw]
      exact e
  have start : inside G k σ (σ x) := by
    unfold inside
    rw [hs.same (hs.localTo x)]
  exact path start hx

omit [Fintype D] in
lemma keep_swap (G : Hypermap D) (k : D → Color) (σ : D → D) (a : Color)
    (x : D) (hx : inside G k σ x) : swap_out G k σ a x = k x := ite_eq_left hx

omit [Fintype D] in
lemma new_inside (hs : Origins G σ)
    (x : D) (hx : inside G k σ x) (he : ¬ inside G k σ (G.edge x)) :
    inside G (swap_out G k σ (k (G.edge x))) σ (G.edge x) := by
  have kept := maintain_inside hs (keep_swap G k σ (k (G.edge x))) hx
  apply inside_along hs kept
  apply connect_of_rel
  exact Or.inr ⟨rfl,Or.inr (by simp [blank,swap_out,he,transposeZero])⟩

end Xinghan.Plane
