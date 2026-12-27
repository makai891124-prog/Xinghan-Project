import ThirteenStarRun

/-! 接触面数的界。偏离正满值的位置逐一计价，计重数。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


variable (t : StarRun P Q R j p₀ q₀)

def StarRun.saturated (fs : List (Face V)) :=
  ∀ e ∈ P.star j fs, t.score e = 2

noncomputable def StarRun.miss (fs : List (Face V)) :=
  ((P.star j fs).filter (fun e => t.score e != 2)).length

noncomputable def StarRun.hits (fs : List (Face V)) :=
  ((P.star j fs).filter (fun e => t.mark e == 2)).length

theorem StarRun.loss (surf : Surface (cut G v).edge x fs) :
    24 + t.miss fs ≤ 2 * (P.star j fs).length := by
  have cost (xs : List (Face V)) (sub : xs ⊆ P.star j fs) :
      (xs.map t.score).sum + ((xs.filter (fun e => t.score e != 2)).length : Int)
        ≤ 2 * (xs.length : Int) := by
    induction xs with
    | nil => simp
    | cons e l ih =>
      have b := (t.bounds surf (sub List.mem_cons_self)).2.1
      have n := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      by_cases eq : t.score e = 2 <;> simp [eq] <;> omega
  have cst := cost _ (fun _ m => m)
  rw [t.both_total surf] at cst
  unfold miss
  omega

include t in
theorem StarRun.at_least (surf : Surface (cut G v).edge x fs) : 12 ≤ (P.star j fs).length := by
  have := t.loss surf
  omega

theorem StarRun.tight (surf : Surface (cut G v).edge x fs) :
    (P.star j fs).length = 12 ↔ t.saturated fs := by
  constructor
  · intro h e m
    have k := t.loss surf
    unfold miss at k
    apply Classical.byContradiction
    intro ne
    have p : e ∈ (P.star j fs).filter (fun a => t.score a != 2) :=
      List.mem_filter.mpr ⟨m,by simpa using ne⟩
    have := List.length_pos_of_mem p
    omega
  intro sat
  have f (xs : List (Face V)) (sub : xs ⊆ P.star j fs) :
      (xs.map t.score).sum = 2 * (xs.length : Int) := by
    induction xs with
    | nil => simp
    | cons e l ih =>
      have b := sat _ (sub List.mem_cons_self)
      have n := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp [b,n]
      omega
  have eq := f _ (fun _ m => m)
  rw [t.both_total surf] at eq
  omega

theorem StarRun.half_hits (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) : t.hits fs = 6 := by
  have f (xs : List (Face V)) (sub : xs ⊆ P.star j fs) :
      (xs.map t.mark).sum =
        2 * ((xs.filter (fun e => t.mark e == 2)).length : Int) := by
    induction xs with
    | nil => simp
    | cons e l ih =>
      have m := sub List.mem_cons_self
      have r := (t.bounds surf m).2.2.1 ((t.tight surf).mp len _ m)
      have n := ih (fun _ y => sub (List.mem_cons_of_mem _ y))
      rcases r with ⟨b,_⟩|⟨b,_⟩ <;> simp [b,n] <;> omega
  have eq := f _ (fun _ m => m)
  rw [t.total surf] at eq
  unfold hits
  omega

theorem StarRun.six_plus_six (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) :
    t.hits fs = 6 ∧ t.flip.hits fs = 6 ∧
    ∀ e ∈ P.star j fs, (t.mark e = 2 ∧ t.flip.mark e = 0) ∨
      (t.mark e = 0 ∧ t.flip.mark e = 2) :=
  ⟨t.half_hits surf len,t.flip.half_hits surf len,fun e m =>
    (t.bounds surf m).2.2.1 ((t.tight surf).mp len e m)⟩

end Xinghan.Joint
