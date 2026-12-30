import TreeSprout

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {u v : List Bool} {d f : Bool} {G H : Finset Shape}

abbrev Marked := Sigma (fun _ : Shape => List Bool)

def marked (d : Bool) (G : Finset Shape) : Finset Marked :=
  G.sigma (fun t => spots d t)

def options (G : Finset Shape) := marked true G ×ˢ (Finset.univ : Finset Bool)

def grown (q : Marked × Bool) := sprout q.1.1 q.1.2 q.2
def highlight (q : Marked × Bool) : Marked := ⟨grown q,q.1.2 ++ [q.2]⟩
def garden (G : Finset Shape) := (options G).image grown
def uniform (G : Finset Shape) (m : ℕ) := ∀ t ∈ G, deg t = m

lemma member_opt {t : Marked × Bool} :
    t ∈ options G ↔ t.1.1 ∈ G ∧ t.1.2 ∈ spots true t.1.1 := by
  simp only [options,marked,Finset.mem_product,Finset.mem_univ,and_true,Finset.mem_sigma]

lemma grow_marked (G : Finset Shape) :
    Set.MapsTo highlight ↑(options G) ↑(marked false (garden G)) := by
  intro x h
  have k := (member_opt.mp h).2
  exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨x,h,rfl⟩,(spot_grows k x.2).2⟩

lemma highlight_inj (G : Finset Shape) : Set.InjOn highlight ↑(options G) := by
  rintro ⟨⟨a,u⟩,d⟩ h ⟨⟨b,v⟩,f⟩ k e
  obtain ⟨rfl,rfl,rfl⟩ := grow_undo (T:=a) (U:=b) (u:=u) (v:=v) (d:=d) (f:=f)
    (member_opt.mp h).2 (member_opt.mp k).2 (congrArg Sigma.fst e)
    (congrArg (fun q : Marked => (q.2 : List Bool)) e)
  rfl

lemma garden_uniform (k : uniform G m) : uniform (garden G) (m+1) := by
  intro t h
  obtain ⟨x,g,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨a,b⟩ := member_opt.mp g
  exact (spot_grows b x.2).1.trans (congrArg (· + 1) (k _ a))

lemma count_marked (k : uniform G m) :
    (marked false G).card = G.card * (m+1) ∧ (marked true G).card = G.card * (2*m+1) := by
  have a (t) (h : t ∈ G) : (spots false t).card = m+1 := by rw [(count_spots t).1,k t h]
  have b (t) (h : t ∈ G) : (spots true t).card = 2*m+1 := by rw [(count_spots t).2,k t h]
  constructor
  · rw [marked,Finset.card_sigma,Finset.sum_congr rfl a,Finset.sum_const,smul_eq_mul]
  rw [marked,Finset.card_sigma,Finset.sum_congr rfl b,Finset.sum_const,smul_eq_mul]

theorem growth_step (k : uniform G m) :
    G.card * (2*m+1) * 2 ≤ (garden G).card * (m+2) := by
  have h := Finset.card_le_card_of_injOn _ (grow_marked G) (highlight_inj G)
  rw [options,Finset.card_product,Finset.card_univ,Fintype.card_bool,
    (count_marked k).2,(count_marked (garden_uniform k)).1] at h
  exact h

end Canopy

end Xinghan.Plane
