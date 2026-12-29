import Balance

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

variable {D : Type} {G : Hypermap D} {k : D → Color}


def blank (k : D → Color) (x : D) : Bool := decide (k x = Color0)

def delta (a b : Color) : Digit :=
  if a = Color0 ∨ b = Color0 then 0 else index b - index a

def polar (G : Hypermap D) (k : D → Color) (x : D) : Digit := delta (k x) (k (G.edge x))

lemma delta_rev : ∀ a b : Color, delta b a = -delta a b := by decide
lemma delta_void : ∀ a b : Color, b ≠ a →
    (delta a b = 0 ↔ decide (a = Color0) = true ∨ decide (b = Color0) = true) := by decide

lemma delta_around : ∀ a b c : Color, c ≠ b → delta a c ≠ 0 → delta b a ≠ 0 →
    delta b a = delta a c := by decide

lemma delta_at_blank : ∀ a b : Color, a ≠ Color0 → b ≠ Color0 →
    delta a b = index b - index a := by decide

theorem chosen (hk : G.Coloring k) : Pins G (blank k) := by
  constructor
  · intro x
    simp [blank,hk.2]
  · intro x h
    have := hk.1 x
    simp [blank] at h ⊢
    rwa [h] at this

variable [Fintype D]

lemma behind (hk : G.Coloring k) (x : D) : k (G.edge (G.node x)) = k x := by
  rw [← hk.2 (G.edge (G.node x)),G.nodeK]

lemma third_colour (hk : G.Coloring k) (h : G.Cubic) (x : D) :
    k (G.edge x) = k (G.node (G.node x)) := by
  have hv := behind hk (G.node (G.node x))
  rwa [G.cubic_eq h] at hv

theorem oriented (hk : G.Coloring k) (h : G.PlainCubic) :
    Flux G (blank k) (polar G k) := by
  constructor
  · intro x
    unfold polar
    rw [G.plain_eq h.plain,delta_rev]
  · exact fun x => delta_void _ _ (hk.1 x)
  · intro x
    have hc := hk.1 (G.node (G.node x))
    rw [behind hk,← third_colour hk h.cubic] at hc
    unfold polar
    rw [behind hk]
    exact delta_around _ _ _ hc.symm

lemma sum_around_blank (hk : G.Coloring k) (h : G.PlainCubic)
    {x : D} (hx : blank k x = true) (n : ℕ) :
    total G.face (fun y => polar G k (G.node (G.node y))) x n =
      index (k (G.edge x)) - index (k (G.edge (G.face^[n] x))) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    let y := G.face^[n+1] x
    have hb : blank k y = true := ((chosen hk).constant_on x _).trans hx
    have h0 := hk.1 y
    have h1 := hk.1 (G.node y)
    simp only [blank,decide_eq_true_eq] at hb
    rw [hb] at h0
    rw [behind hk,hb] at h1
    have he : polar G k (G.node (G.node y)) =
        index (k (G.edge (G.face^[n] x))) - index (k (G.edge y)) := by
      unfold polar
      rw [behind hk,← third_colour hk h.cubic,delta_at_blank _ _ h0 h1.symm]
      unfold y
      rw [iterate_succ_apply',G.plain_eq' h.plain]
    rw [total,ih,he,sub_add_sub_cancel]

theorem balanced_polar (hk : G.Coloring k) (h : G.PlainCubic) :
    Balanced G (blank k) (polar G k) := by
  intro x hx
  unfold balanceAt charge
  rw [sum_around_blank hk h hx,iter_order G.faceI,sub_self]

theorem pin_iff (hp : G.Planar) (h : G.PlainCubic) :
    G.FourColorable ↔ ∃ b u, Pins G b ∧ Flux G b u ∧ Balanced G b u := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨_,_,chosen hk,oriented hk h,balanced_polar hk h⟩
  · rintro ⟨b,u,hb,hu,hf⟩
    exact colour_pins hp h hb hu hf

end Xinghan.Plane
