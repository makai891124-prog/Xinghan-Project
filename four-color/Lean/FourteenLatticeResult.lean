import FourteenLatticeLevel

/-! 整数坐标除以共同正分母来解释有理坐标。没有要求不同顶点落在不同位置。 -/

namespace Xinghan.Joint.Lattice

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge (parity)
variable {α β γ δ ι κ : Int} {q r n : Nat} {c₁ c₂ : Color}
variable {P Q : Point}

def plots (G : Graph V) (d : Int → Prop) :=
  ∃ p : V → Point, ∀ x y, G.edge x y → d (norm (p x) (p y))

def rational (G : Graph V) :=
  ∃ b : Int, b ≠ 0 ∧ plots G (fun a => a = 2*b*b)

def zoom (n : Nat) (P : Point) : Point :=
  (2^n*P.1,2^n*P.2.1,2^n*P.2.2)

theorem size (n : Nat) (P Q : Point) :
    norm (zoom n P) (zoom n Q) = 4^n * norm P Q := by
  have k : (2:Int)^n * 2^n = 4^n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Int.pow_succ,Int.pow_succ]; grind only
  simp only [norm,sq,zoom,← k]
  grind only

theorem shared (h : α ≠ 0) : ∃ n, level n (2*α*α) := by
  induction w : α.natAbs using Nat.strongRecOn generalizing α with
  | ind n ih =>
    by_cases e : 2 ∣ α
    · obtain ⟨a,rfl⟩ := e
      have j : a ≠ 0 := fun k => h (by rw [k,Int.mul_zero])
      have t : a.natAbs < n := by
        rw [Int.natAbs_mul] at w
        change 2*a.natAbs = n at w
        have := Int.natAbs_pos.mpr j
        omega
      obtain ⟨m,q⟩ := ih _ t j rfl
      rw [show 2*(2*a)*(2*a) = 4*(2*a*a) by grind only]
      exact ⟨m+1,above q⟩
    have u := bit α
    unfold sq at u
    exact ⟨0,base.mpr (by rw [Int.mul_assoc]; omega)⟩

theorem fixed (G : Graph V) (n : Nat) :
    Colorable G.edge ↔ plots G (level n) := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨fun x => zoom n (tetra (g x)),fun _ _ e => ⟨0,?_⟩⟩
    rw [size,unit (h _ _ e)]
    rfl
  rintro ⟨p,h⟩
  exact ⟨fun x => read (peel (p x) n),fun _ _ e => observe (h _ _ e)⟩

theorem metric (G : Graph V) : Colorable G.edge ↔ rational G := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨1,by omega,tetra ∘ g,fun _ _ e => unit (h _ _ e)⟩
  rintro ⟨d,k,p,h⟩
  obtain ⟨n,l⟩ := shared k
  apply (fixed G n).mpr
  exact ⟨p,fun x y e => by rw [h _ _ e]; exact l⟩

def target := ∀ (V : Type) (G : Graph V) (s : List V),
  Planar G → Supports G s → rational G

theorem four_iff_metric : FourColor ↔ target :=
  ⟨fun h V G s p u => (metric _).mp (h V G s p u),
    fun h V G s p u => (metric _).mpr (h V G s p u)⟩

end Xinghan.Joint.Lattice
