import FifteenContactCeiling

/-!
有限个等权种子，可把同一个种子带过整棵树。只限制每个结点对应每种真值的边缘错误次数，不假定时刻之间或不同问题之间相互独立。
-/
namespace Xinghan.Marked.Contact.Fault

inductive Tree where
  | leaf (x : Kind)
  | node (q : Kind) (no yes : Tree)


end Xinghan.Marked.Contact.Fault
