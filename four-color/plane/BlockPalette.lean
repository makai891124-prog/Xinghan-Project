import MaskedEdges

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}
variable {T : Tables V} {Z : V → Prop} {M : V → Prop}
/-- Each component of a temporary edge set chooses one name from the
    intersection of all palettes assigned to its vertices. -/
def sectorRel (H : Finset (V × V)) : Setoid V :=
  ⟨connect (viaEdges H),symmetric_parts (fun _ _ e => e.symm)⟩

abbrev Sector (H : Finset (V × V)) := Quotient (sectorRel H)

def sectorAt (H : Finset (V × V)) (v : V) : Sector H :=
  Quotient.mk (sectorRel H) v

variable {L : V → Hue → Prop}

def commonList (L : V → Hue → Prop) (C : Sector H) (u : Hue) :=
  ∀ v, sectorAt H v = C → L v u

abbrev choicesAt (H : Finset (V × V)) (L : V → Hue → Prop) :=
  (C : Sector H) → {u : Hue // commonList L C u}

def directChoice (H : Finset (V × V)) (L : V → Hue → Prop) (s : choicesAt H L) (v : V) :=
  (s (sectorAt H v)).val

lemma direct_valid (s : choicesAt H L) :
    joined H (directChoice H L s) ∧ ∀ v, L v (directChoice H L s v) := by
  refine ⟨via_iff.mpr ?_,fun v => (s (sectorAt H v)).property _ rfl⟩
  intro v w h
  have e : sectorAt H v = sectorAt H w := Quotient.sound h
  rw [directChoice,directChoice,e]

lemma direct_inj (H : Finset (V × V)) (L : V → Hue → Prop) : Injective (directChoice H L) := by
  intro s t r
  funext C
  obtain ⟨v,rfl⟩ := Quotient.mk_surjective C
  apply Subtype.ext
  exact congrFun r v

lemma lift_choice (h : joined H f) (m : ∀ v, L v (f v)) :
    ∃ s : choicesAt H L, directChoice H L s = f := by
  let g : Sector H → Hue := Quotient.lift f (fun _ _ e => via_iff.mp h e)
  have p (C : Sector H) : commonList L C (g C) := by
    intro v r
    rw [←r]
    exact m v
  exact ⟨fun C => ⟨g C,p C⟩,rfl⟩

variable [Fintype V]

def listedRows (H : Finset (V × V)) (L : V → Hue → Prop) :=
  (equalRows H).filter fun f => ∀ v, L v (f v)

lemma listed_mem : f ∈ listedRows H L ↔ joined H f ∧ ∀ v, L v (f v) := by
  simp only [listedRows,equalRows,Finset.mem_filter,Finset.mem_univ,true_and]

def availableProduct (H : Finset (V × V)) (L : V → Hue → Prop) : ℕ :=
  let _ := Fintype.ofFinite (Sector H)
  ∏ C : Sector H, (Finset.univ.filter (commonList L C)).card

theorem product_of_lists (H : Finset (V × V)) (L : V → Hue → Prop) :
    (listedRows H L).card = availableProduct H L := by
  let _ := Fintype.ofFinite (Sector H)
  let lift : choicesAt H L → ↥(listedRows H L) :=
    fun s => ⟨directChoice H L s,listed_mem.mpr (direct_valid _)⟩
  have r : Bijective lift := by
    constructor
    · exact fun _ _ t => direct_inj H L (congrArg Subtype.val t)
    · rintro ⟨f,w⟩
      obtain ⟨e,t⟩ := listed_mem.mp w
      obtain ⟨s,p⟩ := lift_choice e t
      exact ⟨s,Subtype.ext p⟩
  rw [← Fintype.card_coe,← Fintype.card_congr (Equiv.ofBijective _ r)]
  unfold choicesAt availableProduct
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun C _ => Fintype.card_subtype _

end Xinghan.Plane
