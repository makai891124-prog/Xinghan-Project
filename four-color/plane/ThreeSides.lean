import ChangeSide

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}

variable {F : Tables V}

structure SideFamily (A : Reduction.Graph V) (x i a : V) (F : Tables V) : Prop where
  valid : ∀ f ∈ F, carries A x i f
  closed : ∀ f ∈ F, ∀ v ≠ f i, change A.edge x f (f a) v a ∈ F

def sideEvents (F : Tables V) (i : V) :=
  (F ×ˢ (Finset.univ : Finset Hue)).filter (fun d => d.2 ≠ d.1 i)

lemma event_sum (F : Tables V) (i : V) (h : (V → Hue) × Hue → ℕ) :
    ∑ d ∈ sideEvents F i, h d =
      ∑ f ∈ F, ∑ v ∈ (Finset.univ : Finset Hue).erase (f i), h (f,v) := by
  unfold sideEvents
  rw [Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro f _
  have eq : (Finset.univ : Finset Hue).erase (f i) =
      Finset.univ.filter (fun j => j ≠ f i) := by ext j;simp
  rw [eq,Finset.sum_filter]

lemma events_closed (e : SideFamily A x i a F) (k : Shared A x i a b)
    (d : (V → Hue) × Hue) (h : d ∈ sideEvents F i) :
    change_side A.edge x a d ∈ sideEvents F i := by
  rcases d with ⟨f,v⟩
  obtain ⟨m,n⟩ := Finset.mem_filter.mp h
  have u := (Finset.mem_product.mp m).1
  have o := (edge_off k (e.valid _ u)).1
  have eq := (change_avoid A.edge x a i f o n).mpr rfl
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨e.closed _ u _ n,Finset.mem_univ _⟩,fun t => o (t.trans eq)⟩

theorem three_sides (z : CriticalNet R S) (k : Shared (asGraph z.simple) x i a b)
    (ne : a ≠ b) (h : SideFamily (asGraph z.simple) x i a F) :
    F.card = 3 * (F.filter fun f => f a = f b).card := by
  let v := fun d : (V → Hue) × Hue => tally (d.1 a = d.1 b)
  let t := change_side R x a
  have q : ∑ d ∈ sideEvents F i, v (t d) = ∑ d ∈ sideEvents F i, v d :=
    stable_set _ t (side_twice _ _ _) (events_closed h k) v
  rw [event_sum,event_sum] at q
  have r (f : V → Hue) (hf : f ∈ F) :
      ∑ u ∈ (Finset.univ : Finset Hue).erase (f i), v (t (f,u)) = 1 := by
    have m : f b ∈ (Finset.univ : Finset Hue).erase (f i) :=
      Finset.mem_erase.mpr ⟨(edge_off k (h.valid f hf)).2,Finset.mem_univ _⟩
    rw [Finset.sum_eq_single_of_mem (f b) m]
    · obtain ⟨u,w,_⟩ := side_values z k ne (h.valid f hf) (Finset.mem_erase.mp m).1
      exact tally_yes (u.trans w.symm)
    · intro j hj n
      obtain ⟨u,w,_⟩ := side_values z k ne (h.valid f hf) (Finset.mem_erase.mp hj).1
      exact tally_no (fun e => n (u.symm.trans (e.trans w)))
  rw [Finset.sum_congr (g:=fun _ => 1) rfl r] at q
  have size (j : Hue) : ((Finset.univ : Finset Hue).erase j).card = 3 :=
    by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ];rfl
  rw [Finset.card_filter,Finset.mul_sum]
  simp only [v,Finset.sum_const,size,smul_eq_mul,mul_one] at q
  refine q.trans (Finset.sum_congr rfl ?_)
  intro f hf
  by_cases r : f a = f b
  · rw [tally_yes r,ite_eq_left r]
  · rw [tally_no r,ite_eq_right r]

end Xinghan.Plane
