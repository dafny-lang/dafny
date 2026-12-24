using System.Collections.Generic;

namespace Microsoft.Dafny;

public class TwoStateFunction : Function {
  public override string WhatKind => "twostate function";
  public override string WhatKindMentionGhost => WhatKind;
  public TwoStateFunction(IOrigin rangeOrigin, Name nameNode, bool hasStaticKeyword, bool isOpaque,
    List<TypeParameter> typeArgs, List<Formal> ins, Formal? result, Type resultType,
    List<AttributedExpression> req, Specification<FrameExpression> reads, List<AttributedExpression> ens, Specification<Expression> decreases,
    Expression? body, Attributes? attributes, IOrigin? signatureEllipsis)
    : base(rangeOrigin, nameNode, hasStaticKeyword, true, isOpaque, typeArgs, ins, result, resultType, req, reads, ens, decreases, body, null, null, attributes, signatureEllipsis) {
  }
  public override bool ReadsHeap { get { return true; } }
}

public class TwoStatePredicate : TwoStateFunction {
  public override string WhatKind => "twostate predicate";
  public TwoStatePredicate(IOrigin rangeOrigin, Name nameNode, bool hasStaticKeyword, bool isOpaque,
    List<TypeParameter> typeArgs, List<Formal> ins, Formal? result,
    List<AttributedExpression> req, Specification<FrameExpression> reads, List<AttributedExpression> ens, Specification<Expression> decreases,
    Expression? body, Attributes? attributes, IOrigin? signatureEllipsis)
    : base(rangeOrigin, nameNode, hasStaticKeyword, isOpaque, typeArgs, ins, result, Type.Bool, req, reads, ens, decreases, body, attributes, signatureEllipsis) {
  }
}