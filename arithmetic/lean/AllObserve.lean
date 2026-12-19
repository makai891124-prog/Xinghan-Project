import LateFinal
import LocalWait

namespace Xinghan.InfiniteRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Late Finset Filter
open scoped Classical
variable {p q r m x y z a b t N B H i : ℕ} {F : ℕ → ℕ}

def Seen (F : ℕ → ℕ) (x : ℕ) := ∀ᶠ n : ℕ in atTop, Drain (F n) x

def Coherent (F : ℕ → ℕ) : Prop := Seen F 0 ∧ ∀ n, Seen F (F n)

theorem descend (d : Drain x y) (g : Drain y z) : Drain x z := by
  induction d with
  | stop => assumption
  | cons e _ ih => exact .cons e (ih g)

theorem Seen.below (h : Seen F x) (d : Drain x y) : Seen F y := by
  filter_upwards [h] with n k
  exact descend k d

theorem Seen.child (h : Seen F x) (e : Fall x y) : Seen F y :=
  h.below (.cons e (.stop _))

theorem seen_once (s : Coherent F) : Seen F x ↔ ∃ n, Drain (F n) x := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨n,k⟩ := eventually_atTop.mp h
    exact ⟨n,k n le_rfl⟩
  rintro ⟨n,k⟩
  exact (s.2 n).below k

theorem together (s : Coherent F) (U : Finset ℕ) (h : ∀ x ∈ U, Seen F x) :
    ∀ᶠ n : ℕ in atTop, Seen F (F n) ∧ ∀ x ∈ U, Drain (F n) x := by
  have k : ∀ᶠ n : ℕ in atTop, ∀ x ∈ U, Drain (F n) x :=
    (eventually_all_finset U).mpr (fun x hx => h x hx)
  exact k.mono (fun n v => ⟨s.2 n,v⟩)

theorem visible_reach (s : Coherent F) (h : Seen F x) : PrimeReach x := by
  obtain ⟨n,b⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop,
    Drain (F n) 0 ∧ Drain (F n) x from Filter.Eventually.and s.1 h)
  obtain ⟨d,u⟩ := b n le_rfl
  exact (link_zero.mp ((subpath le_rfl d).symm.trans (subpath le_rfl u))).ambient

theorem reach_ground (h : Ground x) : PrimeReach x := (h.cap le_rfl).ambient

theorem step_iff (e : Fall x y) : PrimeReach x ↔ PrimeReach y :=
  ⟨travel (show Link x y x from .up e le_rfl .stop),
    travel (show Link x x y from .down e le_rfl .stop)⟩

def VisibleRoot (F : ℕ → ℕ) := ∃ m, Root m ∧ Seen F m

theorem visible_iff : ¬VisibleRoot F ↔ ∀ x, Seen F x → Ground x := by
  constructor
  · intro n x h
    obtain ⟨m,d,a⟩ := terminal_path x
    by_cases k : m ≤ 2
    · exact descend d (baseGround k)
    have l : 2 < m := by omega
    have z : ¬Split m := by
      intro v
      obtain ⟨y,e⟩ := (split_iff l).mp v
      exact a y e
    exact (n ⟨m,⟨l,z⟩,h.below d⟩).elim
  rintro k ⟨m,u,d⟩
  have t := u.1
  cases k m d with
  | stop => omega
  | cons e _ => exact u.2 ((split_iff t).mpr ⟨_,e⟩)

theorem fixed_fork (s : Coherent F) :
    VisibleRoot F ↔ ∃ m, Root m ∧ ∀ᶠ n : ℕ in atTop, Ground (F n) ∧ Drain (F n) m := by
  constructor
  · rintro ⟨m,h,g⟩
    exact ⟨m,h,Filter.Eventually.and s.1 g⟩
  rintro ⟨m,h,g⟩
  exact ⟨m,h,g.mono fun _ k => k.2⟩

/-- A common upper point need not itself be an unjoinable peak. -/
theorem located (h : Root m) (d : Ground x) (e : Drain x m) :
    ∃ r ≤ x, ¬JoinAt r := by
  by_contra! b
  have v : Link x 0 m := (subpath le_rfl d).symm.trans (subpath le_rfl e)
  have k : Terminal m := fun y a => h.2 ((split_iff h.1).mpr ⟨y,a⟩)
  have u := propagate (stable (confluence.mp b)) v.symm k (.stop _)
  have := h.1
  have := drains_le u
  omega

end Xinghan.InfiniteRows

