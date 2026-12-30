import BandConnection

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {u : I → V} {b : I → Bool} {A : V → V → Prop}
variable {f : V → Hue} {T : Tables V} {H E : Finset (V × V)}

def bandBit (P : I → I → Prop) (i : I) : Bool := decide (bandSign P i = -1)

lemma sign_cases {z : ℤ} (t : z * z = 1) : z = 1 ∨ z = -1 := by
  have q : (z - 1) * (z + 1) = 0 := by
    rw [sub_mul,mul_add,one_mul,mul_one,t]
    omega
  rcases mul_eq_zero.mp q with m|m
  · left; omega
  · right; omega

lemma bit_iff (P : I → I → Prop) (i j : I) :
    bandBit P i = bandBit P j ↔ bandSign P i = bandSign P j := by
  have q (i : I) : bandSign P i = 1 ∨ bandSign P i = -1 := by
    apply sign_cases
    rw [bandSign,leftPulse,mul_mul_mul_comm,pulse_square,glow_pair,one_mul]
  unfold bandBit
  constructor
  · intro t
    rcases q i with a|a <;> rcases q j with b|b <;> simp [a,b] at t ⊢
  · intro t
    rw [t]

def onBand (u : I → V) (b : I → Bool) (f : V → Hue) :=
  ∀ i, (f (u i)).1 = b i

def diskRead (P : I → I → Prop) (u : I → V) (f : V → Hue) : ℤ :=
  if onBand u (bandBit P) f then diskPulse P (fun i => (f (u i)).2 = true) else 0

def diskMoment (P : I → I → Prop) (u : I → V) (T : Tables V) : ℤ :=
  ∑ f ∈ T, diskRead P u f

def pullDisk (A : V → V → Prop) (u : I → V) : I → I → Prop :=
  fun i j => A (u i) (u j)

def liftDisk (A : V → V → Prop) (u : I → V) (S : I → Prop) (v : V) :=
  ∃ i, S i ∧ A (u i) v

omit [Fintype I] [LinearOrder I] in
lemma lift_whole {S : I → Prop} (a : Equivalence A) : whole A (liftDisk A u S) := by
  rintro v w e ⟨i,s,h⟩
  exact ⟨i,s,a.trans h e⟩

omit [Fintype I] [LinearOrder I] in
lemma lift_here {S : I → Prop} (a : Equivalence A) (h : whole (pullDisk A u) S) (i : I) :
    liftDisk A u S (u i) ↔ S i :=
  ⟨fun ⟨_,t,r⟩ => h r t,fun p => ⟨_,p,a.refl _⟩⟩

def flipInk (L : V → Prop) (f : V → Hue) (v : V) : Hue :=
  ((f v).1, if L v then !(f v).2 else (f v).2)

lemma unflipInk (L : V → Prop) (f : V → Hue) : flipInk L (flipInk L f) = f := by
  funext v
  by_cases t : L v <;> simp [flipInk,t]

lemma read_flip (P : I → I → Prop) (u : I → V) (f : V → Hue) (L : V → Prop) :
    diskRead P u (flipInk L f) = diskPulse P (fun i => L (u i)) * diskRead P u f := by
  have r : onBand u (bandBit P) (flipInk L f) = onBand u (bandBit P) f := rfl
  rw [diskRead,diskRead,r]
  split
  · unfold diskPulse
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have e : stamp P i * stamp P i = 1 := by
      rw [stamp,mul_mul_mul_comm,glow_pair,glow_pair,one_mul]
    by_cases t : L (u i) <;> cases q : (f (u i)).2 <;> simp [flipInk,t,q,e]
  · exact (mul_zero _).symm

end Xinghan.Plane
