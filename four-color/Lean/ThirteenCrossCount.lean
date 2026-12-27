import ThirteenCrossEqual

/-! 用同一张顶点表作两次求和。混合差分只留下两个被翻动分量之间的边。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

open Xinghan.Shadow (Seat Ink next raw Chart)
open Xinghan.Shadow.Seat
open Xinghan.Fixed (Wheel Good)
open Xinghan.Kempe (Color Link Two)
open Xinghan.BitFiber (mask)
variable {Y : Seat → V} {f : Ink → Color} {d₁ d₂ : V → Color}

open Xinghan.Shadow.Ink
variable {I J M N : Graph V} {b₀ c₀ : Color}
noncomputable def ones (s : List V) (A : V → Prop) := (piece s A).length

noncomputable def tick (A : Prop) : Nat := if A then 1 else 0

theorem ones_cons (v : V) (s : List V) (A : V → Prop) :
    ones (v :: s) A = ones s A + tick (A v) := by
  by_cases t : A v <;> simp [ones,piece,tick,t]

noncomputable def edges (G : Graph V) (s t : List V) (A B : V → Prop) :=
  (s.map (fun i => ones t (fun j => G.edge i j ∧ A i ∧ B j))).sum

theorem edges_cons (G : Graph V) (s t : List V) (A B : V → Prop) (v : V) :
    edges G (v :: s) t A B = edges G s t A B + ones t (fun j => G.edge v j ∧ A v ∧ B j) := by
  simp [edges,Nat.add_comm]

theorem edges_last (G : Graph V) (s t : List V) (A B : V → Prop) (v : V) :
    edges G s (v :: t) A B = edges G s t A B + ones s (fun i => G.edge i v ∧ A i ∧ B v) := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    rw [edges_cons,edges_cons G s t,ih,ones_cons,ones_cons]
    omega

theorem ones_ext {C : V → Prop} (s : List V) (eq : ∀ i, A i ↔ C i) :
    ones s A = ones s C := congrArg (ones s) (funext fun i => propext (eq i))

theorem edges_symm (G : Graph V) (s t : List V) (A B : V → Prop) :
    edges G s t A B = edges G t s B A := by
  induction s with
  | nil =>
    induction t with
    | nil => rfl
    | cons u t ih =>
      rw [edges_cons,←ih]
      rfl
  | cons v s ih =>
    rw [edges_cons,ih,edges_last]
    apply congrArg (_ + ·)
    exact ones_ext _ (fun i => and_congr ⟨G.symm,G.symm⟩ and_comm)

theorem ones_add (s : List V) (d : ∀ i, A i → ¬B i) (m : ∀ i, K i ↔ A i ∨ B i) :
    ones s K = ones s A + ones s B := by
  induction s with
  | nil => rfl
  | cons u t ih =>
    rw [ones_cons,ones_cons,ones_cons,ih]
    have a := d u
    have b := m u
    unfold tick
    grind only

theorem edges_add (G : Graph V) (s t : List V) (C : V → Prop)
    (d : ∀ i, A i → ¬B i) (m : ∀ i, K i ↔ A i ∨ B i) :
    edges G s t K C = edges G s t A C + edges G s t B C := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    rw [edges_cons,edges_cons,edges_cons,ih]
    have q := d v
    have r := m v
    have f : ones t (fun i => G.edge v i ∧ K v ∧ C i) =
        ones t (fun i => G.edge v i ∧ A v ∧ C i) +
        ones t (fun i => G.edge v i ∧ B v ∧ C i) :=
      ones_add t (by intro; grind only) (by intro; grind only)
    omega

end Xinghan.Joint.Crossing
