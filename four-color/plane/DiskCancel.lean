import DiskReading

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {u : I → V} {b : I → Bool} {A : V → V → Prop}
variable {f : V → Hue} {T : Tables V} {H E : Finset (V × V)}

/-- First bits are fixed along classes. Choosing any union of classes
    and changing all its second bits preserves this collection of rows. -/
structure FlipTable (A : V → V → Prop) (T : Tables V) : Prop where
  eqv : Equivalence A
  agree : ∀ f ∈ T, ∀ ⦃v w⦄, A v w → (f v).1 = (f w).1
  stable : ∀ L, whole A L → ∀ f ∈ T, flipInk L f ∈ T

lemma read_exists (h : diskMoment P u T ≠ 0) : ∃ f ∈ T, onBand u (bandBit P) f := by
  obtain ⟨f,t,r⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨f,t,?_⟩
  by_contra k
  exact r (ite_eq_right k)

theorem moment_even (a : FlipTable A T) (h : diskMoment P u T ≠ 0) :
    evenBlocks P (pullDisk A u) := by
  intro S p
  let L := liftDisk A u S
  have r := a.stable L (lift_whole a.eqv)
  have e : (fun i => L (u i)) = S := funext fun i => propext (lift_here a.eqv p i)
  apply mul_right_cancel₀ h
  rw [one_mul,diskMoment,Finset.mul_sum]
  symm
  apply Finset.sum_nbij' (flipInk L) (flipInk L) r r
    (fun f _ => unflipInk _ _) (fun f _ => unflipInk _ _)
  intro f _
  rw [read_flip,e,←mul_assoc,pulse_square,one_mul]

theorem moment_forces (a : FlipTable A T) (h : diskMoment P u T ≠ 0) :
    Resonates P (pullDisk A u) := by
  obtain ⟨f,t,q⟩ := read_exists h
  refine ⟨moment_even a h,?_⟩
  intro i j r
  exact (bit_iff P i j).mp ((q i).symm.trans ((a.agree _ t r).trans (q j)))

lemma same_ink (h : evenBlocks P (pullDisk A u))
    (e : ∀ ⦃i j⦄, A i j → f i = f j) :
    diskRead P u f = if onBand u (bandBit P) f then 1 else 0 := by
  have s : whole (pullDisk A u) (fun i => (f (u i)).2 = true) := by
    intro i j a t
    rw [← e a]
    exact t
  rw [diskRead,h _ s]

end Xinghan.Plane
