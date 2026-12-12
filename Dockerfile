FROM ubuntu:22.04 AS compiler
RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates curl gcc g++ binutils libtinfo5 libtinfo6 libncurses5 libxml2 libssl3 libsqlite3-dev \
    && rm -rf /var/lib/apt/lists/*
ARG CANGJIE_URL="https://cangjie-lang.cn/v1/files/auth/downLoad?nsId=142267&fileName=cangjie-sdk-linux-x64-1.0.5.tar.gz&objectKey=698acf46bd66ae22b62330b0"
RUN curl --fail --location --retry 3 "$CANGJIE_URL" -o /tmp/cangjie.tar.gz \
    && echo 'bacad84df8e0281c5395bab4c40e481e3ea6cc712eed5c953903b0d561a14562  /tmp/cangjie.tar.gz' | sha256sum -c - \
    && tar -xzf /tmp/cangjie.tar.gz -C /opt && rm /tmp/cangjie.tar.gz
ENV CANGJIE_HOME=/opt/cangjie PATH="/opt/cangjie/bin:${PATH}" \
    LD_LIBRARY_PATH=/opt/cangjie/runtime/lib/linux_x86_64_cjnative
WORKDIR /app
COPY generated/engine.cj generated/engine.cj
COPY native/Host.cj native/Host.cj
RUN cjc generated/engine.cj native/Host.cj -lsqlite3 -o /app/sprouts

FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends \
    libsqlite3-0 libatomic1 libstdc++6 libgcc-s1 util-linux ca-certificates \
    && rm -rf /var/lib/apt/lists/* \
    && useradd --system --uid 10001 --create-home sprouts
WORKDIR /app
COPY --from=compiler /app/sprouts /app/sprouts
COPY --from=compiler /opt/cangjie/runtime/lib/linux_x86_64_cjnative /opt/cangjie/runtime/lib/linux_x86_64_cjnative
COPY --from=compiler /opt/cangjie/LICENSE /opt/cangjie/LICENSE
COPY --from=compiler /opt/cangjie/Open_Source_Software_Notice.docx /opt/cangjie/Open_Source_Software_Notice.docx
COPY web web
COPY THIRD_PARTY.md /app/THIRD_PARTY.md
COPY scripts/entrypoint.sh /app/entrypoint.sh
ENV LD_LIBRARY_PATH=/opt/cangjie/runtime/lib/linux_x86_64_cjnative \
    SPROUTS_DATA=/data SPROUTS_ASSETS=/app/web PORT=8080
RUN chmod 755 /app/entrypoint.sh && chmod -R a+rX /app /opt/cangjie
EXPOSE 8080
ENTRYPOINT ["/app/entrypoint.sh"]
