import DiskCancel

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {u : I → V} {b : I → Bool} {A : V → V → Prop}
variable {f : V → Hue} {T : Tables V} {H E : Finset (V × V)}

structure FlatBatch (A : V → V → Prop) (T : Tables V) : Prop where
  eqv : Equivalence A
  rows : ∀ f, f ∈ T ↔ ∀ ⦃v w⦄, A v w → f v = f w

def bandCount (u : I → V) (b : I → Bool) (T : Tables V) : ℤ :=
  ((T.filter (onBand u b)).card : ℤ)

def firstFixed (P : I → I → Prop) (b : I → Bool) : Prop :=
  ∀ ⦃i j⦄, P i j → b i = b j

def baseCount (u : I → V) (T : Tables V) := bandCount u (fun _ => false) T

lemma flat_flip (a : FlatBatch A T) : FlipTable A T := by
  refine ⟨a.eqv,fun f hf _ _ h => congrArg Prod.fst ((a.rows f).mp hf h),?_⟩
  intro L p f hf
  apply (a.rows _).mpr
  intro i j e
  have b : L i ↔ L j := ⟨p e,p (a.eqv.symm e)⟩
  rw [flipInk,flipInk,(a.rows f).mp hf e,propext b]

def shiftFirst (L : V → Prop) (f : V → Hue) (v : V) : Hue :=
  ((f v).1 ^^ decide (L v),(f v).2)

lemma shift_twice (L : V → Prop) (f : V → Hue) : shiftFirst L (shiftFirst L f) = f := by
  funext v
  simp [shiftFirst]

lemma flat_shift (a : FlatBatch A T) {L : V → Prop} (p : whole A L) (m : f ∈ T) :
    shiftFirst L f ∈ T := by
  apply (a.rows _).mpr
  intro i j e
  have b : L i ↔ L j := ⟨p e,p (a.eqv.symm e)⟩
  rw [shiftFirst,shiftFirst,(a.rows f).mp m e,propext b]

omit [Fintype I] [LinearOrder I] in
lemma flat_equal (a : FlatBatch A T) (d : firstFixed (pullDisk A u) b) :
    bandCount u b T = baseCount u T := by
  let L := liftDisk A u (fun i => b i = true)
  have p : whole A L := lift_whole a.eqv
  have r : whole (pullDisk A u) (fun i => b i = true) :=
    fun _ _ h t => (d h).symm.trans t
  have e (i : I) : decide (L (u i)) = b i := by
    have t : L (u i) ↔ b i = true := lift_here a.eqv r i
    simp [t]
  unfold baseCount bandCount
  congr 1
  apply Finset.card_nbij' (shiftFirst L) (shiftFirst L) _ _
    (fun f _ => shift_twice _ _) (fun f _ => shift_twice _ _)
  · intro f h
    obtain ⟨m,q⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨flat_shift a p m,
      fun i => by simp [shiftFirst,e i,q i]⟩
  · intro f h
    obtain ⟨m,q⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨flat_shift a p m,
      fun i => by simp [shiftFirst,e i,q i]⟩

omit [Fintype I] [LinearOrder I] in
lemma band_formula (a : FlatBatch A T) (u : I → V) (b : I → Bool) :
    bandCount u b T = if firstFixed (pullDisk A u) b then baseCount u T else 0 := by
  split
  next d => exact flat_equal a d
  next d =>
    have q : T.filter (onBand u b) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro f m
      obtain ⟨h,p⟩ := Finset.mem_filter.mp m
      exact d (fun i j r => (p i).symm.trans
        ((congrArg Prod.fst ((a.rows f).mp h r)).trans (p j)))
    simp [bandCount,q]

theorem disk_formula (a : FlatBatch A T) (u : I → V) (P : I → I → Prop) :
    diskMoment P u T = if Resonates P (pullDisk A u) then baseCount u T else 0 := by
  split
  next h =>
    have r : firstFixed (pullDisk A u) (bandBit P) :=
      fun _ _ t => (bit_iff _ _ _).mpr (h.bands t)
    rw [←flat_equal a r,diskMoment,bandCount,←Finset.sum_boole]
    exact Finset.sum_congr rfl fun f t => same_ink h.even ((a.rows f).mp t)
  next h =>
    exact Classical.byContradiction fun d => h (moment_forces (flat_flip a) d)

end Xinghan.Plane
