import TreeStrip

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

lemma step_sum : ∀ (x : Hue) (a b : Digit), a ≠ b →
    vec (vec x (axis a)) (axis b) = vec x (axis (-a-b)) := by decide

theorem run_strip {w : List Digit} (g : Run T w a) (x : Hue) :
    ∃ t : List Hue, Strip T x t (vec x (axis a)) ∧ record x t (vec x (axis a)) = w := by
  induction g generalizing x with
  | tip u => exact ⟨[],.base (arrive _ _).1,congrArg (fun j => [j]) (arrive x u).2⟩
  | @join l r p q a b _ _ e il ir =>
    obtain ⟨s,k,h⟩ := il x
    obtain ⟨t,j,g⟩ := ir (vec x (axis a))
    rw [step_sum _ _ _ e] at j g
    exact ⟨_,.split k j (arrive _ _).1,by rw [record_join,h,g]⟩

def advance (x : Hue) : List Digit → List Hue
  | [] => []
  | i :: s =>
    let y := vec x (axis i)
    y :: advance y s

lemma follow (k : Strip T x s y) (tail : List Digit) :
    advance x (record x s y ++ tail) = s ++ y :: advance y tail := by
  induction k generalizing tail with
  | base h => simp [record,advance,decode_diff _ _ h]
  | split _ _ _ il ir =>
    rw [record_join,List.append_assoc,il,ir,List.append_assoc,List.cons_append]

lemma curve_inj (k : Strip T x s y) (j : Strip U x t z) (e : record x s y = record x t z) :
    s = t ∧ y = z := by
  have h := follow k []
  rw [e,follow j,advance,advance] at h
  have p := congrArg List.reverse h
  rw [List.reverse_append,List.reverse_append,List.reverse_singleton,List.reverse_singleton,
    List.singleton_append,List.singleton_append,List.cons.injEq] at p
  exact ⟨List.reverse_inj.mp p.2.symm,p.1.symm⟩

theorem shared_strip (x : Hue) :
    shared T U ↔ ∃ s y, Strip T x s y ∧ Strip U x s y := by
  constructor
  · rintro ⟨w,h,g⟩
    obtain ⟨a,l⟩ := parses_run.mp h
    obtain ⟨b,r⟩ := parses_run.mp g
    obtain ⟨s,k,u⟩ := run_strip l x
    obtain ⟨t,j,v⟩ := run_strip r x
    obtain ⟨d,e⟩ := curve_inj k j (u.trans v.symm)
    exact ⟨_,_,k,by rw [d,e]; exact j⟩
  rintro ⟨_,_,k,j⟩
  exact strip_shared k j

end Canopy

end Xinghan.Plane
