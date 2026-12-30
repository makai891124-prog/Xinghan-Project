import TreeCouple

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

lemma splice_unique {x' y' : List Digit}
    (f : x ∈ commonRows (fit P leaf) (fit Q leaf)) (g : y ∈ atRoot A B (entryAt (earlier P) x))
    (h : x' ∈ commonRows (fit P leaf) (fit Q leaf)) (k : y' ∈ atRoot A B (entryAt (earlier P) x'))
    (e : splice (earlier P) x y = splice (earlier P) x' y') : x = x' ∧ y = y' := by
  obtain ⟨_,i⟩ := common_witness.mp f
  obtain ⟨_,j⟩ := common_witness.mp h
  obtain ⟨a,b⟩ := ext_parts (both_runs.mp i).1
  obtain ⟨u,v⟩ := ext_parts (both_runs.mp j).1
  have m := (both_runs.mp g).1
  have n := (both_runs.mp k).1
  obtain ⟨c,t,w⟩ := compare_parts e (a.trans u.symm) ((card_run m).trans (card_run n).symm)
  subst y'
  have d := run_unique m n
  rw [splice,c,d,w] at b
  exact ⟨b.trans v.symm,rfl⟩

theorem joined_count (g : earlier P = earlier Q) (a : deg A = deg B) :
    overlap (fit P A) (fit Q B) =
    overlap (fit P leaf) (fit Q leaf) * ways A B := by
  let E := commonRows (fit P leaf) (fit Q leaf)
  let c := fun x => atRoot A B (entryAt (earlier P) x)
  have size : (E.sigma c).card = E.card * ways A B := by
    rw [Finset.card_sigma,Finset.sum_const_nat (fun x _ => atRoot_card A B (entryAt (earlier P) x))]
  change (commonRows (fit P A) (fit Q B)).card = E.card * ways A B
  rw [←size]
  symm
  apply Finset.card_bij (fun v _ => splice (earlier P) v.1 v.2)
  · intro v h
    obtain ⟨i,j⟩ := Finset.mem_sigma.mp h
    exact couple g i j
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ k e
    obtain ⟨f₁,f₂⟩ := Finset.mem_sigma.mp h
    obtain ⟨g₁,g₂⟩ := Finset.mem_sigma.mp k
    obtain ⟨rfl,rfl⟩ := splice_unique (x:=x) (y:=y) (x':=x') (y':=y') f₁ f₂ g₁ g₂ e
    rfl
  intro w h
  obtain ⟨p,i,x,j,d⟩ := uncouple g a h
  exact ⟨⟨p,x⟩,Finset.mem_sigma.mpr ⟨i,j⟩,d⟩

theorem factor_ways (g : earlier P = earlier Q) (a : deg A = deg B) :
    ways (fit P A) (fit Q B) = ways (fit P leaf) (fit Q leaf) * ways A B := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
  rw [←overlap_ways,joined_count g a,overlap_ways,mul_assoc]

theorem factor_iff (g : earlier P = earlier Q) (a : deg A = deg B) :
    shared (fit P A) (fit Q B) ↔ shared (fit P leaf) (fit Q leaf) ∧ shared A B := by
  simp only [←ways_positive,factor_ways g a,Nat.pos_iff_ne_zero,ne_eq,mul_eq_zero,not_or]

end Canopy

end Xinghan.Plane
