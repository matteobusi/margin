/- Margin protocol model, in three layers; `README.md` says what to read.

1. `MarginModel/Abstract.lean`: the contract: the protocol and its goal.
2. `MarginModel/Spec.lean`: Margin's protocol, a refinement of layer 1.
3. `MarginModel/Concrete.lean`: algorithms and formats, a refinement of layer 2.

`MarginModel/Sanity.lean`: the properties are not vacuous, and each check is needed. -/
module

public import MarginModel.Abstract
public import MarginModel.Spec
public import MarginModel.Concrete
public import MarginModel.Sanity
