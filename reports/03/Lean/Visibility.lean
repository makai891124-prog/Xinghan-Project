import Replay
import Hierarchy

/-! The same scalar comparison is tested by two histories, each of
half the budget. The menu is a list: sublists retain chronological order. -/
namespace Visibility
open Replay Replay.Hist JointCost
variable {X : Type}

def items : Hist X → List X
  | point x => [x]
  | join h g => items h ++ items g

theorem positive (h : Hist X) : 0 < (items h).length := by
  induction h with
  | point x => simp [items]
  | join h g ih ig => simp [items]; omega

theorem realize (xs : List X) (p : 0 < xs.length) : ∃ h : Hist X, items h = xs := by
  induction xs with
  | nil => simp at p
  | cons x xs ih =>
    by_cases e : xs = []
    · exact ⟨point x,by rw [e]; rfl⟩
    · obtain ⟨g,hg⟩ := ih (List.length_pos_iff.mpr e)
      exact ⟨join (point x) g,by simp [items,hg]⟩

theorem factor (h : Hist X) (p : 2 ≤ (items h).length) :
    ∃ g f : Hist X, items h = items g ++ items f ∧
      (items g).length = (items h).length / 2 ∧
      (items f).length = (items h).length - (items h).length / 2 := by
  let l := items h
  have hl : 2 ≤ l.length := p
  obtain ⟨g,hg⟩ := realize (l.take (l.length/2)) (by rw [List.length_take]; omega)
  obtain ⟨f,hf⟩ := realize (l.drop (l.length/2)) (by rw [List.length_drop]; omega)
  refine ⟨g,f,?_⟩
  change l = _ ∧ _ = l.length / 2 ∧ _ = l.length - l.length / 2
  rw [hg,hf,List.take_append_drop,List.length_take,List.length_drop]
  simp [Nat.min_eq_left (show l.length / 2 ≤ l.length by omega)]

/-- Flattened lists determine all memory entries. -/
def collect (q : X → Bool) (m : Memory) (xs : List X) :=
  xs.foldl (fun v x => fuse v (read q (point x))) m

theorem collect_items (q : X → Bool) (m : Memory) (h : Hist X) :
    collect q m (items h) = fuse m (read q h) := by
  induction h generalizing m with
  | point x => rfl
  | join h g ih ig =>
    unfold collect at *
    rw [items,List.foldl_append,ih,ig,assoc,Replay.read]

theorem flat (cs : System X) {h g : Hist X} (eq : items h = items g) :
    price cs h = price cs g := by
  apply ext_price
  intro q
  have a := collect_items q .lo h
  have b := collect_items q .hi h
  rw [eq,collect_items] at a b
  cases ha : read q h <;> cases hb : read q g <;>
    simp [ha,hb,fuse] at *

def Scalar (menu : List X) (s t : System X) (k : Nat) : Prop :=
  ∀ h : Hist X, (items h).Sublist menu → (items h).length ≤ k → price s h = price t h

def Paired (menu : List X) (s t : System X) (k : Nat) : Prop :=
  ∀ h g : Hist X, (items h ++ items g).Sublist menu →
    (items h).length ≤ k → (items g).length ≤ k → distance s h g = distance t h g

theorem halves {h g f : Hist X} {menu : List X}
    (e : items h = items g ++ items f) (sub : (items h).Sublist menu) :
    (items g).Sublist menu ∧ (items f).Sublist menu := by
  rw [e] at sub
  exact ⟨(List.sublist_append_left _ _).trans sub,(List.sublist_append_right _ _).trans sub⟩

theorem restore {menu : List X} {s t : System X} {k : Nat} (p : Paired menu s t k)
    (h : Hist X) (sub : (items h).Sublist menu) (le : (items h).length ≤ 2*k) :
    price s h = price t h := by
  by_cases two : 2 ≤ (items h).length
  · obtain ⟨g,f,e,eg,ef⟩ := factor h two
    obtain ⟨sg,sf⟩ := halves e sub
    have a := restore p g sg (by omega)
    have b := restore p f sf (by omega)
    have d := p g f (by rw [←e]; exact sub) (by omega) (by omega)
    have w := lift_difference s t g f a b
    have E : items h = items (join g f) := e
    rw [flat s E,flat t E]
    omega
  · cases h with
    | point x => rw [singleton,singleton]
    | join g f =>
      have u := positive g
      have v := positive f
      rw [items,List.length_append] at two
      omega
termination_by (items h).length
decreasing_by all_goals omega

/-- Exact budget equivalence. The no-query case is included. -/
theorem paired_iff (menu : List X) (s t : System X) (k : Nat) :
    Paired menu s t k ↔ Scalar menu s t (2*k) := by
  refine ⟨restore,?_⟩
  intro e h g sub a b
  have u := e h ((List.sublist_append_left _ _).trans sub) (by omega)
  have v := e g ((List.sublist_append_right _ _).trans sub) (by omega)
  have w := e (join h g) sub (by rw [items,List.length_append]; omega)
  simp [distance,u,v,w]

/-- A bag of rows is a cut system on the column predicates. -/
def transpose (xs : List X) : System (Test X) :=
  xs.map (fun x => (fun q => q x, 1))

theorem all_bits (x : X) (h : Hist (Test X)) :
    ((items h).all (fun q => q x) = true ↔ read (fun q => q x) h = .hi) ∧
    ((items h).all (fun q => !(q x)) = true ↔ read (fun q => q x) h = .lo) := by
  induction h with
  | point q => cases e : q x <;> simp [items,Replay.read,e]
  | join h g ih ig =>
    simp only [items,List.all_append,Bool.and_eq_true,ih.1,ih.2,ig.1,ig.2,Replay.read]
    cases read (fun q => q x) h <;> cases read (fun q => q x) g <;> decide

theorem transpose_price (xs : List X) (h : Hist (Test X)) :
    (price (transpose xs) h : Int) = Hierarchy.price (items h) xs := by
  have n := positive h
  have e : (items h).isEmpty = false := by
    cases hm : items h with
    | nil => simp [hm] at n
    | cons => rfl
  simp only [Hierarchy.price,e,Bool.false_eq_true,ite_false,hit,
    List.all_map,Function.comp_def,Hierarchy.neg]
  induction xs with
  | nil => simp [transpose,price]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := all_bits x h
    change (price (((fun q => q x),1)::transpose xs) h : Int) = _
    simp only [price,List.length_cons,List.countP_cons,a,b]
    cases read (fun q => q x) h <;> simp [bit] <;> omega

/-- Minimal price discrepancy order equals twice the first per-arm
budget when the order is even. No claim about the runtime of a suffix. -/
theorem exact_width {s t : System X} {menu : List X} {r : Nat}
    (sz : menu.length = 2*r)
    (full : ∃ h : Hist X, items h = menu ∧ price s h ≠ price t h)
    (low : ∀ h, (items h).Sublist menu → (items h).length < 2*r → price s h = price t h)
    (k : Nat) : Paired menu s t k ↔ k < r := by
  rw [paired_iff]
  obtain ⟨h,e,ne⟩ := full
  constructor
  · intro u
    apply Nat.lt_of_not_ge
    intro ge
    exact ne (u h (by rw [e]; exact .refl _) (by rw [e,sz]; omega))
  · exact fun lt g sub le => low g sub (by omega)

open Parity
theorem parity_width (n k : Nat) :
    let d := 2*n+2
    Paired (coords d) (transpose (side d false)) (transpose (side d true)) k ↔ k ≤ n := by
  intro d
  have len : (coords d).length = 2*(n+1) := by rw [length_coords]; unfold d; omega
  obtain ⟨low,ne⟩ := Hierarchy.even_example n
  obtain ⟨h,e⟩ := realize (coords d) (by omega)
  rw [←Nat.lt_succ_iff]
  apply exact_width len
  · refine ⟨h,e,fun p => ne ?_⟩
    change Hierarchy.price (coords d) (side d false) = Hierarchy.price (coords d) (side d true)
    rw [←e,←transpose_price,←transpose_price,p]
  · intro g sub lt
    have u := low (items g) sub (by unfold d at *; omega)
    rw [←transpose_price,←transpose_price] at u
    exact Int.ofNat_inj.mp u

end Visibility




