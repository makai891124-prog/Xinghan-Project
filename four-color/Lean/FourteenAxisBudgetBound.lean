import FourteenAxisBudgetAxis

/-! T 次同时观测，在一条直线上至多分清 2T+1 份不同的符号历史。 -/

namespace Xinghan.Joint.AxisBudget

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point)
open GridWindow (Camera axes)
open OriginPlane (pull scale add)
variable {a b p q : Point} {c : Camera} {x₀ y₀ r t m n : Int}
  {F : List Camera} {N k i j : Nat}

def score (a b : Point) (t : Int) : List Camera → Nat
  | [] => 0
  | c :: F => spent a b c t + score a b t F

def record (F : List Camera) (p : Point) := F.map (fun c => read c p)

def resolves (F : List Camera) (a b : Point) (t : Nat → Int) (N : Nat) :=
  ∀ i j, i < j → j ≤ N → record F (site a b (t i)) ≠ record F (site a b (t j))

theorem full (a b : Point) (x₀ : Int) (F : List Camera) : score a b x₀ F ≤ 2 * F.length := by
  induction F with
  | nil => simp [score]
  | cons c F ih =>
    have t := two a b c x₀
    rw [score,List.length_cons]
    omega

theorem follows (h : x₀ ≤ y₀) (a b : Point) (F : List Camera) :
    score a b x₀ F ≤ score a b y₀ F ∧
    (score a b x₀ F = score a b y₀ F →
    record F (site a b x₀) = record F (site a b y₀)) := by
  induction F with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | cons c F ih =>
    have w := ih.1
    have t := (mono h a b c).1
    simp only [score]
    refine ⟨by omega,fun e => ?_⟩
    change read c _ :: record F _ = read c _ :: record F _
    rw [(mono h a b c).2 (by omega),ih.2 (by omega)]

theorem strict (h : x₀ ≤ y₀)
    (u : record F (site a b x₀) ≠ record F (site a b y₀)) :
    score a b x₀ F < score a b y₀ F := by
  have z := follows h a b F
  exact Nat.lt_of_le_of_ne z.1 (fun e => u (z.2 e))

theorem ceiling {t : Nat → Int} (g : ∀ i, i < N → t i ≤ t (i+1))
    (e : resolves F a b t N) : N + 1 ≤ 2 * F.length + 1 := by
  have u (i : Nat) (w : i ≤ N) : i ≤ score a b (t i) F := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have k := strict (g i w) (e i (i+1) (Nat.lt_succ_self i) w)
      exact Nat.le_trans (Nat.succ_le_succ (ih (by omega))) k
  exact Nat.succ_le_succ (Nat.le_trans (u N (Nat.le_refl _)) (full _ _ _ _))

theorem witness (h : c ∈ F) (j : read c p ≠ read c q) : record F p ≠ record F q := by
  intro e
  induction F with
  | nil => cases h
  | cons d F ih =>
    change read d p :: record F p = read d q :: record F q at e
    have r := List.cons.inj e
    rcases List.mem_cons.mp h with rfl|k
    · exact j r.1
    exact ih k r.2

end Xinghan.Joint.AxisBudget
