import ThirteenAdLatch
import ThirteenVanish

/-! 将另一个坐标上的翻转拉回真实的输入批。有限性把单向限制提升为等价。 -/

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


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}


variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

theorem Halves.bit {I : Type} {S : (I → Bool) → Prop} (k : I) (b : Bool)
    (pres : ∀ σ, S σ → S (toggleAt k σ)) :
    Halves S (fun σ => σ k = b) := by
  refine ⟨toggleAt k,fun {a c} e => (toggle_inverse k a).symm.trans
    ((congrArg (toggleAt k) e).trans (toggle_inverse k c)),fun σ h => ⟨pres σ h,?_⟩⟩
  simp only [toggleAt,ReturnOrder.set_at]
  cases b <;> simp

theorem Halves.pull {X Y : Type} {S T : Y → Prop} {g : X → Y}
    (h : Halves S T) (inj : Function.Injective g) (range : ∀ u, S u ↔ ∃ i, g i = u) :
    Halves (fun _ => True) (fun i => T (g i)) := by
  obtain ⟨m,n,t⟩ := h
  have ok (i : X) : S (g i) := (range _).mpr ⟨i,rfl⟩
  have get (i : X) := (range _).mp (t _ (ok i)).1
  let r (i : X) := Classical.choose (get i)
  have eq (i : X) : g (r i) = m (g i) := Classical.choose_spec (get i)
  refine ⟨r,fun {i j} e => inj (n ((eq i).symm.trans ((congrArg g e).trans (eq j)))),
    fun i _ => ⟨trivial,?_⟩⟩
  simp only [eq]
  exact (t _ (ok i)).2

theorem Panel.row_halves (P : Panel G v x l f c) (inj : Function.Injective φ)
    (h : P.rowSet j p₀ φ) (ne : j ≠ k) (b : Bool) :
    Halves (fun _ => True) (fun i => φ i k = b) := by
  have keep (σ : Bits G v x l c) (m : σ j = p₀) : toggleAt k σ j = p₀ :=
    (ReturnOrder.set_off _ _ ne).trans m
  exact Halves.pull (Halves.bit (S := fun σ => σ j = p₀) k b keep) inj h

theorem Panel.bit_iff (P : Panel G v x l f c)
    (inj : Function.Injective ι) (h : P.rowSet j p₀ ι) (ne : j ≠ k)
    {m : K G v x l c'} {b d : Bool}
    (s : ∀ η, η m = b → ι η k = d) : ∀ η, η m = b ↔ ι η k = d := by
  let L := switchCube (ids (laneSupport x l) (cut G v).edge c')
  have nd : L.Nodup := Fixed.cube_nodup (ids_nd _ _ _)
  have total (η) : η ∈ L := Fixed.cube_total (ids_all _ _ _) η
  have first := Halves.bit (S := fun _ => True) m b (fun _ _ => trivial)
  have second := P.row_halves inj h ne d
  exact fun i => ⟨s i,Halves.rigid nd total first second (fun η _ => s η) i trivial⟩

end Xinghan.Joint
