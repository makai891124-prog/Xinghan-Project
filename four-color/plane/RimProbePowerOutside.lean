import RimProbePowerPins

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy
variable {n : ℕ} {a b c : Hue} {u : List Hue} {P S : List Hue → Prop}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V}
variable {f : V → Hue} {K : Finset V} {w : Fin 5 → Hue} {s : Fin 5}

def bars3 (b : Bool) : List PinSpace :=
  [fun _ => (b,false),fun i => (b,decide (i=0)),fun i => (b,decide (i=1))]

lemma bars3.clean (b : Bool) : (bars3 b).Nodup := by
  have t : (fun _ : Fin 5 => (b,false)) ≠ fun i => (b,decide (i=0)) :=
    fun d => by simpa using congrFun d 0
  have u : (fun _ : Fin 5 => (b,false)) ≠ fun i => (b,decide (i=1)) :=
    fun d => by simpa using congrFun d 1
  have v : (fun i : Fin 5 => (b,decide (i=0))) ≠ fun i => (b,decide (i=1)) :=
    fun d => by simpa using congrFun d 0
  simp [bars3,List.nodup_cons,t,u,v]

lemma bars3.view (b : Bool) (x : PinSpace) (m : x ∈ bars3 b) (i : Fin 5) :
    (x i).1 = b := by
  simp only [bars3,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> rfl

theorem no_power_plane : ¬Drawn (allApart (I:=Fin 5)) := by
  intro h
  have z : Neighbours (allApart (I:=Fin 5)) := allApart.simple
  apply (drawing_excludes (A:=asGraph z) h).2
  refine ⟨bars3 false,bars3 true,rfl,rfl,bars3.clean _,bars3.clean _,?_⟩
  intro x y a b i e
  have t := congrArg Prod.fst e
  rw [bars3.view _ _ a _,bars3.view _ _ b _] at t
  exact Bool.false_ne_true t

lemma pins_locate (f : PinSpace → Hue) (k : combines f) {i : Fin 5}
    (t : ∀ x, f x = barInk f (x i)) (j : Fin 5) :
    spot (f ∘ powerPin ringTags) j ↔ j = i := by
  rw [← ringTags.mark i j]
  unfold spot
  simp only [comp_apply,t,k.one.eq_iff,powerPin]

theorem power_pins_unique (f g : PinSpace → Hue) (k : combines f) (r : combines g)
    (e : f ∘ powerPin ringTags = g ∘ powerPin ringTags) : f = g := by
  obtain ⟨i,t⟩ := k.project
  obtain ⟨j,h⟩ := r.project
  have m : i = j := (pins_locate _ r h i).mp (by rw [← e];exact (pins_locate _ k t _).mpr rfl)
  subst j
  funext x
  obtain ⟨a,b⟩ := ringTags.hit i (x i)
  calc
    f x = f (powerPin ringTags a) := by
      rw [t x,t (powerPin ringTags a)]
      exact congrArg (barInk f) b.symm
    _ = g (powerPin ringTags a) := congrFun e a
    _ = g x := by
      rw [h x,h (powerPin ringTags a)]
      exact congrArg (barInk g) b
end Frontier

end Xinghan.Plane
