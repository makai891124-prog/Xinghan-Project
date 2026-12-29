import ThreePins

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}


abbrev Fifth := Fin 5

structure Flow5 (G : Hypermap D) (u : D → Fifth) : Prop where
  active : ∀ x, u x ≠ 0
  edge : ∀ x, u (G.edge x) = -u x
  node : ∀ x, u x + u (G.node x) + u (G.node (G.node x)) = 0

def repeated (G : Hypermap D) (u : D → Fifth) (x : D) : Prop :=
  u x = u (G.node x) ∨ u x = u (G.node (G.node x))

def oneOf (x y z : Bool) : Prop :=
  (x = true ∧ y = false ∧ z = false) ∨ (x = false ∧ y = true ∧ z = false) ∨
  (x = false ∧ y = false ∧ z = true)

/-- One common choice per node. An edge is available only when its
    value is repeated at *both* ends. -/
structure Match5 (G : Hypermap D) (u : D → Fifth) (s : D → Bool) : Prop where
  edge : ∀ x, s (G.edge x) = s x
  node : ∀ x, oneOf (s x) (s (G.node x)) (s (G.node (G.node x)))
  use : ∀ x, s x = true → repeated G u x

def hue (x : Fifth) : Color := if x = 1 ∨ x = -1 then Color1 else Color2

def painted (x : Fifth) (b : Bool) : Color := if b then Color3 else hue x

lemma hue_neg : ∀ u : Fifth, hue (-u) = hue u := by decide
lemma paint_live : ∀ (u : Fifth) (b : Bool), painted u b ≠ Color0 := by decide

lemma flow_triple : ∀ a b : Fifth, a ≠ 0 → b ≠ 0 → -(a+b) ≠ 0 →
    (a = b ∧ b ≠ -(a+b)) ∨ (a = -(a+b) ∧ a ≠ b) ∨
      (b = -(a+b) ∧ a ≠ b) := by decide

lemma third_hue : ∀ a b : Fifth, a ≠ 0 → b ≠ 0 → -(a+b) ≠ 0 →
    a = b ∨ a = -(a+b) → addc (hue (-(a+b))) (hue b) = Color3 := by decide

lemma first_hue {a b c : Fifth} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (sum : a+b+c = 0) (h : a = b ∨ a = c) : addc (hue c) (hue b) = Color3 := by
  have eq := eq_neg_of_add_eq_zero_right sum
  rw [eq] at h hc ⊢
  exact third_hue _ _ ha hb hc h

lemma rotate_sum {a b c : Fifth} (s : a+b+c = 0) : b+c+a = 0 := by
  rw [add_comm _ a,←add_assoc,s]

lemma paint_balance {a b c : Fifth} {i j k : Bool}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (sum : a+b+c = 0) (one : oneOf i j k)
    (h1 : i = true → a = b ∨ a = c) (h2 : j = true → b = c ∨ b = a)
    (h3 : k = true → c = a ∨ c = b) :
    addc (painted c k) (painted b j) = painted a i := by
  rcases one with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact first_hue ha hb hc sum (h1 rfl)
  · change addc (hue c) Color3 = hue a
    rw [← first_hue hb hc ha (rotate_sum sum) (h2 rfl),addcC (hue a),addKc]
  · change addc Color3 (hue b) = hue a
    rw [← first_hue hc ha hb (rotate_sum (rotate_sum sum)) (h3 rfl),addcC (hue b),addcK]

variable [Fintype D] {u : D → Fifth} {s : D → Bool}

theorem paint_tait (h : G.Cubic) (hu : Flow5 G u) (hs : Match5 G u s) :
    Tait G (fun x => painted (u x) (s x)) := by
  constructor
  · intro x
    rw [hs.edge,hu.edge,painted,painted,hue_neg]
  · intro x
    exact paint_live _ _
  · intro x
    apply paint_balance (hu.active _) (hu.active _) (hu.active _) (hu.node x) (hs.node x) (hs.use x)
    · intro e
      have hv := hs.use (G.node x) e
      rwa [repeated,G.cubic_eq h] at hv
    · intro e
      have hv := hs.use (G.node (G.node x)) e
      rwa [repeated,G.cubic_eq h] at hv

theorem from_five (hp : G.Planar) (h : G.PlainCubic) (hu : Flow5 G u) (hs : Match5 G u s) :
    G.FourColorable :=
  integrate_tait hp h (paint_tait h.cubic hu hs)

end Xinghan.Plane
