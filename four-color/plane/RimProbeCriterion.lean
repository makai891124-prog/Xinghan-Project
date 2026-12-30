import RimProbeDouble

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}

lemma gap_small {t : Six} {x y : Hue} (a : gap t x y) : shared t ≤ 2 := by
  obtain ⟨d,m,n,o,p,r,s,v,w⟩ := a
  let C := west t ∩ east t
  have g : y ∉ C := by
    intro b
    have k := (Finset.mem_inter.mp b).2
    simp [east,r,s,v,w] at k
  have q : x ∉ insert y C := by
    intro b
    have k := (Finset.mem_inter.mp ((Finset.mem_insert.mp b).resolve_left d)).1
    simp [west,m,n,o,p] at k
  have h := Finset.card_le_univ (insert x (insert y C))
  rw [Finset.card_insert_of_notMem q,Finset.card_insert_of_notMem g,
      show Fintype.card Hue = 4 by decide] at h
  change C.card ≤ 2
  omega

variable [Fintype V]

lemma law_criterion (z : Hex R u) (p : ∀ f ∈ T, Kempe.Proper R f)
    (w : Stable R T) :
    Sealed u T ↔ ∀ t, nearSix t → Law u T t := by
  constructor
  · exact fun a _ n => (z.to_patch p w a).intersection n
  intro k f v x y a
  have m : 0 < weightAt u T (f ∘ u) := weight_positive.mpr ⟨f,v,rfl⟩
  have l := gap_small a
  have g : (↑(shared (f ∘ u)) : ℤ) - 2 ≤ 0 := by omega
  have r : 0 ≤ scale u T := weight_nonneg _ _ _
  rw [show weightAt u T (f ∘ u) = _ from k _ (z.near (p _ v))] at m
  exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg g r)) m

theorem sector_exit (z : Hex R u) (p : Kempe.Proper R f) :
    (∃ g, connect (inkStep R) f g ∧ ∃ x y, gap (g ∘ u) x y) ↔
    ∃ t, nearSix t ∧ ¬ Law u (sector R f) t := by
  have a := law_criterion z (fun _ m => turns_keep p (sector_mem.mp m)) (sector_stable R f)
  simpa only [Sealed,sector_mem,not_forall,not_not,exists_prop,not_imp] using not_congr a

theorem double_profile (z : Hex R u) :
    (¬∃ l : Bool ⊕ V → Hue, Kempe.Proper (putTwo R u) l) ↔
    ∀ t, nearSix t → Law u (validRows (allEdges R)) t := by
  rw [← law_criterion z (fun _ m => rim_rows.mp m) (table_stable R),two_iff]
  simp only [Sealed,rim_rows,not_exists,not_and]

theorem double_shared (z : Hex R u) :
    (∃ l : Bool ⊕ V → Hue, Kempe.Proper (putTwo R u) l) ↔
    ∃ f : V → Hue, Kempe.Proper R f ∧ shared (f ∘ u) ≤ 2 := by
  constructor
  · intro b
    obtain ⟨f,p,_,_,v⟩ := (two_iff _ _).mp b
    exact ⟨f,p,gap_small v⟩
  · rintro ⟨f,p,d⟩
    by_contra bad
    have a := (double_profile z).mp bad
    have q := (law_criterion z (fun _ m => rim_rows.mp m) (table_stable R)).mpr a
    have e := (z.to_patch (fun _ m => rim_rows.mp m) (table_stable R) q).all_shared
      (rim_rows.mpr p)
    omega

end Frontier

end Xinghan.Plane
