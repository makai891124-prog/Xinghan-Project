import LanePick

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V : Type} {P : V → V} {S : V → V → Prop} {a b c x y : V}


variable {f g : V → Bool}

structure Rhythm (P : V → V) (S : V → V → Prop) (f : V → Bool) : Prop where
  stay : ∀ x, f (P x) = f x
  alternate : ∀ {x y}, S x y → f y = !(f x)

structure PortChoice (P : V → V) (S : V → V → Prop) (g : V → Bool) : Prop where
  pick : ∀ x, g (P x) = !(g x)
  pass : ∀ {x y}, S x y → g y = !(g x)
  blocked : ∀ x, startPort S x → g x = false

/-- At two closed ends of one lane the readings must be opposite. -/
def EndsAgree (P : V → V) (S : V → V → Prop) (f : V → Bool) : Prop :=
  ∀ x y, startPort S x → startPort S y → connect S x (P y) → f x ≠ f y

lemma gate_start (e : EndsAgree P S f) (ha : startPort S a) :
    laneGate P S f a = f a := by
  have hr := reference_mem P S a
  have hs := hr.2 ⟨a,lane_mem _ _ _,ha⟩
  rw [laneGate]
  split
  next p =>
    exact congrArg f (start_eq hs (start_forward ha p)).symm
  next p =>
    have q := start_forward hs ((show onLane S (P a) (reference P S a) from
      Or.resolve_left hr.1 p).symm)
    exact (show ∀ u v : Bool, u ≠ v → (!u) = v by decide) _ _ (e _ _ hs ha q)

theorem choose_ports (h : Lanes P S) (rh : Rhythm P S f) (e : EndsAgree P S f) :
    ∃ g, PortChoice P S g := by
  refine ⟨fun a => laneGate P S f a ^^ f a,?_⟩
  constructor
  · intro x
    rw [gate_turn h,rh.stay]
    exact (show ∀ a b : Bool, ((!a) ^^ b) = !(a ^^ b) by decide) _ _
  · intro x y hy
    rw [gate_same h f (a:=x) (b:=y) (Or.inl (connect_of_rel hy)),rh.alternate hy]
    exact (show ∀ a b : Bool, (a ^^ (!b)) = !(a ^^ b) by decide) _ _
  · intro x hx
    rw [gate_start e hx,Bool.xor_self]

theorem ports_agree (rh : Rhythm P S f) (hc : PortChoice P S g) : EndsAgree P S f := by
  have same {x y} (p : connect S x y) : (g x ^^ f x) = (g y ^^ f y) := by
    induction p with
    | refl => rfl
    | tail _ t ih =>
      rw [ih,hc.pass t,rh.alternate t]
      exact (show ∀ a b : Bool, (a ^^ b) = ((!a) ^^ (!b)) by decide) _ _
  intro x y hx hy p
  have eq := same p
  rw [hc.blocked x hx,hc.pick,hc.blocked y hy,rh.stay] at eq
  exact (show ∀ a b : Bool, (false ^^ a) = ((!false) ^^ b) → a ≠ b by decide) _ _ eq

/-- n transitions run through n+1 stations. A blocked-end walk of even
    length in stations has odd transition count. -/
def EvenLanes (P : V → V) (S : V → V → Prop) : Prop :=
  ∀ x y n, startPort S x → startPort S y → Steps S n x (P y) → n % 2 = 1

lemma parity_reading (rh : Rhythm P S f) {n : ℕ} (p : Steps S n x y) :
    f y = if n % 2 = 1 then !(f x) else f x := by
  induction p with
  | stay => simp
  | @go n x y z u _ ih =>
    rw [ih,rh.alternate u]
    by_cases e : n % 2 = 1
    · simp [e, show (n+1)%2 ≠ 1 by omega]
    · simp [e, show (n+1)%2 = 1 by omega]

theorem parity_ports (h : Lanes P S) (rh : Rhythm P S f) :
    (∃ g, PortChoice P S g) ↔ EvenLanes P S := by
  constructor
  · rintro ⟨g,hg⟩ x y n hx hy p
    have ne := ports_agree rh hg x y hx hy (as_path p)
    have eq := parity_reading rh p
    rw [rh.stay] at eq
    by_contra h0
    exact ne (eq.trans (ite_eq_right h0)).symm
  · intro e
    apply choose_ports h rh
    intro x y hx hy p
    obtain ⟨n,hp⟩ := paths_count p
    have eq := parity_reading rh hp
    rw [rh.stay,ite_eq_left (e x y n hx hy hp)] at eq
    exact (show ∀ a b : Bool, b = (!a) → a ≠ b by decide) _ _ eq

end Xinghan.Plane
