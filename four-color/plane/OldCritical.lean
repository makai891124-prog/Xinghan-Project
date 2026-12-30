import MinorBridge

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S : Finset V} {A B : Reduction.Graph V}

theorem keep_names (h : CoversNames A.edge S) (m : Reduction.Minor A B) :
    CoversNames B.edge S := by
  induction m with
  | sub sub => exact fun i j e => h i j (sub i j e)
  | @contract A i j e =>
    have stay (v : V) (hv : v ∈ S) : Reduction.rename i j v ∈ S := by
      by_cases d : v = i
      · rw [d,Reduction.rename_at];exact (h i j e).2
      · rwa [Reduction.rename_off d]
    rintro _ _ ⟨_,a,b,t,rfl,rfl⟩
    exact ⟨stay _ (h _ _ t).1,stay _ (h _ _ t).2⟩
  | trans _ _ ih1 ih2 => exact ih2 (ih1 h)

def toBits : Quad ≃ Boundary.Color := Fintype.equivOfCardEq (by decide)

theorem palette_iff : CanUse R Quad ↔ Boundary.Colorable R := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨toBits ∘ f,fun i j e q => hf i j e (toBits.injective q)⟩
  · rintro ⟨f,hf⟩
    exact ⟨toBits.symm ∘ f,fun i j e q => hf i j e (toBits.symm.injective q)⟩

theorem names_support (hs : CoversNames A.edge S) : Reduction.Supports A S.toList :=
  ⟨Finset.nodup_toList _,fun i j h => ⟨Finset.mem_toList.mpr (hs i j h).1,
    Finset.mem_toList.mpr (hs i j h).2⟩⟩

theorem critical_graph (z : CriticalNet R S) :
    Reduction.Critical (asGraph z.simple) S.toList := by
  refine ⟨names_support z.names,fun c => z.failure (palette_iff.mpr c),?_⟩
  intro A l m hl small
  let T := S ∩ l.toFinset
  have cap : T.card ≤ l.toFinset.card := Finset.card_le_card Finset.inter_subset_right
  rw [List.toFinset_card_of_nodup hl.1] at cap
  rw [Finset.length_toList] at small
  have sub : T ⊂ S := ⟨Finset.inter_subset_left,
    fun t => by have : S.card ≤ T.card := Finset.card_le_card t;omega⟩
  have old := keep_names z.names m
  apply palette_iff.mp
  apply z.smaller sub (undirected_graph _) (drawing_minor z.drawn m)
  intro i j e
  exact ⟨Finset.mem_inter.mpr ⟨(old _ _ e).1,List.mem_toFinset.mpr (hl.2 i j e).1⟩,
    Finset.mem_inter.mpr ⟨(old _ _ e).2,List.mem_toFinset.mpr (hl.2 i j e).2⟩⟩

end Xinghan.Plane
