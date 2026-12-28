import FourteenCommonFrameAxis

/-! 一组图形允许的转角由两组投影次序精确给出。时间层可以分簇选择与交换。 -/

namespace Xinghan.Joint.CommonFrame

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open RotatingField (half sheet)
variable {X F R I : Type} [LE R] {L : List X} {π : X → R} {σ : X → Bool}
  {H : F → X → R × R} {f : X → Color} {j : F} {a b t : R}

def admissible (H : F → X → R × R) (f : X → Color) (L : List X) (j : F) :=
  ordered (fun p => (H j p).1) (fun p => (f p).1) L ∧
  ordered (fun p => (H j p).2) (fun p => (f p).2) L

def sees (H : F → X → R × R) (f : X → Color) (L : List X)
    (c : RotatingField.Frame F R) :=
  ∀ p, p ∈ L → sheet H (f p) c p

noncomputable def place (d : R) (H : F → X → R × R) (f : X → Color)
    (L : List X) (j : F) : RotatingField.Frame F R :=
  (j,center d (fun p => (H j p).1) (fun p => (f p).1) L,
    center d (fun p => (H j p).2) (fun p => (f p).2) L)

variable (transR : ∀ a b c : R, a ≤ b → b ≤ c → a ≤ c)
  (total : ∀ a b : R, a ≤ b ∨ b ≤ a)

include transR in
theorem required {c : RotatingField.Frame F R} (h : sees H f L c) :
    admissible H f L c.1 :=
  ⟨before transR (t := c.2.1) (fun p u => (h p u).1),
   before transR (t := c.2.2) (fun p u => (h p u).2)⟩

include transR total in
theorem choose (d : R) (h : admissible H f L j) : sees H f L (place d H f L j) :=
  fun p u => ⟨build transR total d h.1 p u,build transR total d h.2 p u⟩

include transR total in
theorem timing (d : R) (θ : I → F) (visits : I → List X) (f : X → Color) :
    (∃ φ : I → RotatingField.Frame F R, ∀ i, (φ i).1 = θ i ∧ sees H f (visits i) (φ i))
      ↔ ∀ i, admissible H f (visits i) (θ i) := by
  constructor
  · rintro ⟨φ,k⟩ i
    rw [← (k i).1]
    exact required transR (k i).2
  exact fun k => ⟨fun i => place d H f (visits i) (θ i),
    fun i => ⟨rfl,choose transR total d (k i)⟩⟩

theorem restrict {M : List X} (h : admissible H f L j) (e : ∀ p, p ∈ M → p ∈ L) :
    admissible H f M j :=
  ⟨fun p u q v => h.1 p (e _ u) q (e _ v),fun p u q v => h.2 p (e _ u) q (e _ v)⟩

theorem exchange {M : List X} (h : L.Perm M) :
    admissible H f L j ↔ admissible H f M j :=
  ⟨fun k => restrict k (fun _ => h.mem_iff.mpr),fun k => restrict k (fun _ => h.mem_iff.mp)⟩

theorem force {p q : X} {i : F} (u : p ∈ L) (v : q ∈ L) (m : HalfTurn.order_flip H i j)
    (e : admissible H f L i) (g : admissible H f L j)
    (anti : ∀ a b : R, a ≤ b → b ≤ a → a = b) :
    ((f p).1 ≠ (f q).1 → (H i p).1 = (H i q).1) ∧
    ((f p).2 ≠ (f q).2 → (H i p).2 = (H i q).2) := by
  constructor
  · intro h
    cases a : (f p).1 <;> cases b : (f q).1
    · exact False.elim (h (a.trans b.symm))
    · exact anti _ _ (e.1 p u q v a b) ((m q p).1.mpr (g.1 p u q v a b))
    · exact anti _ _ ((m p q).1.mpr (g.1 q v p u b a)) (e.1 q v p u b a)
    exact False.elim (h (a.trans b.symm))
  intro h
  cases a : (f p).2 <;> cases b : (f q).2
  · exact False.elim (h (a.trans b.symm))
  · exact anti _ _ (e.2 p u q v a b) ((m q p).2.mpr (g.2 p u q v a b))
  · exact anti _ _ ((m p q).2.mpr (g.2 q v p u b a)) (e.2 q v p u b a)
  exact False.elim (h (a.trans b.symm))

end Xinghan.Joint.CommonFrame
