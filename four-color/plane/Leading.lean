import Slices

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {I : Type}


/-- The top alternating difference sees only the slopes. In particular
    the constant terms, including all prescribed targets, drop out. -/
theorem mixed_permanent (l : List I) (distinct : l.Nodup) (r : List (Term I))
    (size : r.length = l.length) (good : ∀ u ∈ r, AffineOn u l) (s : I → Digit) :
    mixed l (product r) s = perm l (r.map Term.coeff) := by
  induction l generalizing r with
  | nil =>
    have e : r = [] := List.eq_nil_of_length_eq_zero size
    subst r
    rfl
  | cons i l ih =>
    obtain ⟨outside,nd⟩ := List.nodup_cons.mp distinct
    let term := fun (a : Term I) (p t : List (Term I)) (v : I → Digit) =>
      vary i a.body v * product
        (p.map (fun u => u.atSlot i 1) ++ t.map (fun u => u.atSlot i 2)) v
    have expand : vary i (product r) = fun v => cuts (fun a p t => term a p t v) [] r :=
      funext (product_step i r)
    rw [mixed,expand,mixed_cuts,perm]
    have hmap := cuts_map
      (fun c q t => c i * perm l (q ++ t)) Term.coeff ([] : List (Term I)) r
    rw [List.map_nil] at hmap
    rw [hmap]
    apply cuts_eq
    intro a p t he
    rw [List.nil_append] at he
    subst r
    have ha := good a (by simp)
    let rem := p.map (fun u => u.atSlot i 1) ++ t.map (fun u => u.atSlot i 2)
    have ht : term a p t = fun v => a.coeff i * product rem v := by
      funext v
      unfold term
      rw [ha i List.mem_cons_self]
    have hs : rem.length = l.length := by
      simp only [rem,List.length_append,List.length_map]
      simp only [List.length_append,List.length_cons] at size
      omega
    have hg : ∀ u ∈ rem, AffineOn u l := by
      intro u hu
      rcases List.mem_append.mp hu with h|h
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        exact restrict_term v 1 (good _ (List.mem_append.mpr (Or.inl hv))) outside
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        exact restrict_term v 2 (good _ (List.mem_append.mpr
          (Or.inr (List.mem_cons_of_mem _ hv)))) outside
    rw [ht,mixed_scale,ih nd rem hs hg]
    simp only [rem,List.map_append,List.map_map,comp_def,Term.atSlot]

/-- Linear forms whose scalar outputs are in the same three-element field. -/
def dot [Fintype I] (a s : I → Digit) : Digit := ∑ j, a j * s j

lemma vary_dot [Fintype I] (a : I → Digit) (i : I) (s : I → Digit) :
    vary i (dot a) s = a i := by
  unfold vary dot
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [update_self,update_self,← mul_sub,show (2 : Digit)-1=1 by decide,mul_one]
  · intro j _ he
    rw [update_of_ne he,update_of_ne he, sub_self]
  · simp

def affine [Fintype I] (a : I → Digit) (c : Digit) : Term I := ⟨a,fun s => dot a s + c⟩

theorem affine_good [Fintype I] (a : I → Digit) (c : Digit) (l : List I) :
    AffineOn (affine a c) l := by
  intro i _ s
  change (dot a (update s i 2) + c) - (dot a (update s i 1) + c) = a i
  rw [add_sub_add_right_eq_sub]
  exact vary_dot a i s

end Xinghan.Plane
