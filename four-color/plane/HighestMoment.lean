import DiskExpansion

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {u : I → V} {b : I → Bool} {A : V → V → Prop}
variable {f : V → Hue} {T : Tables V} {H E : Finset (V × V)}
variable [Fintype V]

/-- All restrictions to the one ordered boundary of the same edge set. -/
def diskOrderOn (E : Finset (V × V)) (u : I → V) :=
  ∀ H ⊆ E, DiskOrder (edgeDisk u H)

omit [Fintype V] in
lemma disk_member (a : diskOrderOn E u) (h : P ∈ diskTypes E u) : DiskOrder P := by
  obtain ⟨H,t,rfl⟩ := Finset.mem_image.mp h
  exact a H (Finset.mem_powerset.mp t)

def leadingDisk (E : Finset (V × V)) (u : I → V) (P : I → I → Prop) :=
  P ∈ diskTypes E u ∧ diskCoeff E u P ≠ 0 ∧
    ∀ Q ∈ diskTypes E u, diskCoeff E u Q ≠ 0 → arcScore Q ≤ arcScore P

lemma leading_exists (u : I → V) (h : (validRows E).Nonempty) :
    ∃ P, leadingDisk E u P := by
  let L := (diskTypes E u).filter (fun Q => diskCoeff E u Q ≠ 0)
  obtain ⟨Q,q,r⟩ := coefficient_exists u h
  have ne : L.Nonempty := ⟨Q,Finset.mem_filter.mpr ⟨q,r⟩⟩
  obtain ⟨P,p,s⟩ := Finset.exists_max_image _ arcScore ne
  obtain ⟨m,n⟩ := Finset.mem_filter.mp p
  exact ⟨P,m,n,fun _ t w => s _ (Finset.mem_filter.mpr ⟨t,w⟩)⟩

/-- The coefficient of maximal score is visible in the signed count itself.
    Other terms of equal score are allowed, but cannot contribute here. -/
theorem highest_moment (a : diskOrderOn E u) (p : leadingDisk E u P) :
    diskMoment P u (validRows E) = diskCoeff E u P := by
  have z := disk_member a p.1
  rw [moment_expansion,Finset.sum_eq_single_of_mem _ p.1]
  · exact ite_eq_left (self_resonates z)
  · intro Q q t
    split
    next r =>
      by_contra d
      exact t (score_rigid z (disk_member a q) r (p.2.2 Q q d)).symm
    next => rfl

theorem visible_disk (a : diskOrderOn E u) (h : (validRows E).Nonempty) :
    ∃ P, DiskOrder P ∧ diskMoment P u (validRows E) ≠ 0 := by
  obtain ⟨P,p⟩ := leading_exists u h
  exact ⟨P,disk_member a p.1,by rw [highest_moment a p]; exact p.2.1⟩

end Xinghan.Plane
